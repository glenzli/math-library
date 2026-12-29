import MathLibrary.ApproximationTheory.BernsteinShape
import Mathlib.Analysis.Calculus.Taylor

namespace MathLibrary.ApproximationTheory
open Set Filter Polynomial
open scoped BigOperators unitInterval Topology Polynomial
noncomputable section

def biasRaw (n r : ℕ) (x : I) : ℝ :=
  ∑ k∈Finset.range (n+1), ((k:ℝ)-(n:ℝ)*x)^r*bernstein n k x

def biasMoment (n r : ℕ) (x : I) : ℝ :=
  ∑ k∈Finset.range (n+1), ((k:ℝ)/n-x)^r*bernstein n k x

def biasP (x : I) : ℝ := (x:ℝ)*(1-x)

theorem bias_basis_pascal (n k : ℕ) (hk : k≤n) (x : I) :
    bernstein (n+1) (k+1) x=(1-(x:ℝ))*bernstein n (k+1) x+(x:ℝ)*bernstein n k x := by
  rcases eq_or_lt_of_le hk with rfl|h
  · simp [bernstein_apply,pow_succ]
    ring
  · simp only [bernstein_apply,Nat.choose_succ_succ,Nat.cast_add]
    rw [show n+1-(k+1)=n-k by omega,show n-k=(n-(k+1))+1 by omega]
    rw [pow_succ (1-(x:ℝ)),pow_succ (x:ℝ)]
    ring

theorem bias_expect_succ (n : ℕ) (x : I) (g : ℕ→ℝ) :
    ∑ k∈Finset.range (n+2),g k*bernstein (n+1) k x =
      ∑ k∈Finset.range (n+1),((1-(x:ℝ))*g k+(x:ℝ)*g (k+1))*bernstein n k x := by
  rw [Finset.sum_range_succ']
  have hzero : bernstein (n+1) 0 x=(1-(x:ℝ))*bernstein n 0 x := by
    simp [bernstein_apply,pow_succ,mul_comm]
  rw [hzero]
  have he : (∑ k∈Finset.range (n+1), g (k+1)*bernstein (n+1) (k+1) x) =
      ∑ k∈Finset.range (n+1),g (k+1)*((1-(x:ℝ))*bernstein n (k+1) x+(x:ℝ)*bernstein n k x) := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [bias_basis_pascal n k (by have h:=Finset.mem_range.mp hk; omega)]
  rw [he]
  simp_rw [mul_add,add_mul,Finset.sum_add_distrib]
  have hs : (∑ k∈Finset.range (n+1),g (k+1)*((1-(x:ℝ))*bernstein n (k+1) x))+
      g 0*((1-(x:ℝ))*bernstein n 0 x) = ∑ k∈Finset.range (n+1),g k*((1-(x:ℝ))*bernstein n k x) := by
    rw [← Finset.sum_range_succ' (fun k=>g k*((1-(x:ℝ))*bernstein n k x)) (n+1),Finset.sum_range_succ]
    simp [bernstein_apply]
  rw [add_assoc, add_comm (∑ k∈Finset.range (n+1),g (k+1)*((x:ℝ)*bernstein n k x)), ← add_assoc,hs]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro k _ <;> ring

theorem bias_raw_zero (n : ℕ) (x : I) : biasRaw n 0 x=1 := by
  simp [biasRaw,shape_bernstein_probability]

theorem bias_raw_rec (n r : ℕ) (x : I) :
    biasRaw (n+1) r x =
      ∑ j∈Finset.range (r+1), (r.choose j:ℝ) *
        ((1-(x:ℝ))*(-(x:ℝ))^(r-j)+(x:ℝ)*(1-(x:ℝ))^(r-j))*biasRaw n j x := by
  unfold biasRaw
  rw [bias_expect_succ]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k hk
  push_cast
  let z : ℝ := (k:ℝ)-(n:ℝ)*x
  have ha : (k:ℝ)-((n:ℝ)+1)*x=z+(-(x:ℝ)) := by dsimp [z]; ring
  have hb : (k:ℝ)+1-((n:ℝ)+1)*x=z+(1-(x:ℝ)) := by dsimp [z]; ring
  rw [ha,hb]
  simp only [add_pow,Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  dsimp [z]
  ring

theorem bias_raw_origin (r : ℕ) (hr : 0<r) (x : I) : biasRaw 0 r x=0 := by
  simp [biasRaw,bernstein_apply,zero_pow hr.ne']

theorem bias_moment_scale (n r : ℕ) (hn : n≠0) (x : I) :
    biasMoment n r x=biasRaw n r x/(n:ℝ)^r := by
  unfold biasMoment biasRaw
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k _
  have hN : (n:ℝ)≠0 := by exact_mod_cast hn
  rw [show (k:ℝ)/n-x=((k:ℝ)-(n:ℝ)*x)/n by field_simp [hN]]
  rw [div_pow]
  ring

theorem bias_raw_one (n : ℕ) (x : I) : biasRaw n 1 x=0 := by
  induction n with
  | zero => exact bias_raw_origin 1 (by decide) x
  | succ n ih =>
    rw [bias_raw_rec]
    norm_num [Finset.sum_range_succ, Nat.choose, bias_raw_zero, ih]
    ring

theorem bias_raw_two (n : ℕ) (x : I) : biasRaw n 2 x=(n:ℝ)*biasP x := by
  induction n with
  | zero => simp [bias_raw_origin 2 (by decide)]
  | succ n ih =>
    rw [bias_raw_rec]
    norm_num [Finset.sum_range_succ, Nat.choose, bias_raw_zero, bias_raw_one, ih, biasP]
    ring

theorem bias_raw_three (n : ℕ) (x : I) : biasRaw n 3 x=(n:ℝ)*biasP x*(1-2*(x:ℝ)) := by
  induction n with
  | zero => simp [bias_raw_origin 3 (by decide)]
  | succ n ih =>
    rw [bias_raw_rec]
    norm_num [Finset.sum_range_succ, Nat.choose, bias_raw_zero, bias_raw_one,bias_raw_two,ih,biasP]
    ring

theorem bias_raw_four (n : ℕ) (x : I) :
    biasRaw n 4 x=3*(n:ℝ)^2*biasP x^2+(n:ℝ)*biasP x*(1-6*biasP x) := by
  induction n with
  | zero => simp [bias_raw_origin 4 (by decide)]
  | succ n ih =>
    rw [bias_raw_rec]
    norm_num [Finset.sum_range_succ, Nat.choose, bias_raw_zero, bias_raw_one,bias_raw_two,bias_raw_three,ih,biasP]
    ring

theorem bias_raw_five (n : ℕ) (x : I) :
    biasRaw n 5 x=10*(n:ℝ)^2*biasP x^2*(1-2*(x:ℝ))+(n:ℝ)*biasP x*(1-2*(x:ℝ))*(1-12*biasP x) := by
  induction n with
  | zero => simp [bias_raw_origin 5 (by decide)]
  | succ n ih =>
    rw [bias_raw_rec]
    norm_num [Finset.sum_range_succ, Nat.choose, bias_raw_zero, bias_raw_one,bias_raw_two,bias_raw_three,bias_raw_four,ih,biasP]
    ring

theorem bias_raw_six (n : ℕ) (x : I) :
    biasRaw n 6 x=15*(n:ℝ)^3*biasP x^3+(n:ℝ)^2*biasP x^2*(25-130*biasP x)+(n:ℝ)*biasP x*(1-30*biasP x+120*biasP x^2) := by
  induction n with
  | zero => simp [bias_raw_origin 6 (by decide)]
  | succ n ih =>
    rw [bias_raw_rec]
    norm_num [Finset.sum_range_succ, Nat.choose, bias_raw_zero, bias_raw_one,bias_raw_two,bias_raw_three,bias_raw_four,bias_raw_five,ih,biasP]
    ring

/-- Math Workspace anchor: h-3ca4f707138f031e
对任意 n≥1 及闭区间 x，真实二项权 K/n−x 的第1至4阶中心矩正是(24.1)，第6阶绝对矩统一≤161/n³。 -/
theorem bias_moment_formulas (n : ℕ) (hn : n≠0) (x : I) :
    biasMoment n 0 x=1 ∧ biasMoment n 1 x=0 ∧ biasMoment n 2 x=biasP x/n ∧
    biasMoment n 3 x=biasP x*(1-2*(x:ℝ))/(n:ℝ)^2 ∧
    biasMoment n 4 x=3*biasP x^2/(n:ℝ)^2+biasP x*(1-6*biasP x)/(n:ℝ)^3 := by
  have hN : (n:ℝ)≠0 := by exact_mod_cast hn
  simp only [bias_moment_scale n _ hn x,bias_raw_zero,bias_raw_one,bias_raw_two,bias_raw_three,bias_raw_four]
  refine ⟨by simp,by simp,?_,?_,?_⟩ <;> field_simp [hN]

theorem bias_p_bounds (x : I) : 0≤biasP x ∧ biasP x≤1 := by
  unfold biasP
  exact ⟨mul_nonneg x.2.1 (sub_nonneg.mpr x.2.2),by nlinarith [sq_nonneg ((x:ℝ)-1/2)]⟩

theorem bias_moment_even_bounds (n : ℕ) (hn : n≠0) (x : I) :
    biasMoment n 2 x≤1/(n:ℝ) ∧ biasMoment n 4 x≤4/(n:ℝ)^2 ∧ biasMoment n 6 x≤161/(n:ℝ)^3 := by
  have hN : (1:ℝ)≤n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  have hp := bias_p_bounds x
  have hp2 : biasP x^2≤1 := by nlinarith [mul_nonneg hp.1 (sub_nonneg.mpr hp.2)]
  have hp3 : biasP x^3≤1 := by
    calc
      _ = biasP x^2*biasP x := by ring
      _ ≤ 1*1 := mul_le_mul hp2 hp.2 hp.1 zero_le_one
      _ = _ := by norm_num
  have h2 : (n:ℝ)≤(n:ℝ)^2 := by nlinarith
  have h3 : (n:ℝ)^2≤(n:ℝ)^3 := by
    nlinarith [mul_nonneg (sq_nonneg (n:ℝ)) (sub_nonneg.mpr hN)]
  have np : (n:ℝ)*biasP x≤n := by nlinarith [mul_nonneg (show 0≤(n:ℝ) by positivity) (sub_nonneg.mpr hp.2)]
  have n2p : (n:ℝ)^2*biasP x^2≤(n:ℝ)^2 := by nlinarith [mul_nonneg (sq_nonneg (n:ℝ)) (sub_nonneg.mpr hp2)]
  have n3p : (n:ℝ)^3*biasP x^3≤(n:ℝ)^3 := by
    nlinarith [mul_nonneg (show 0≤(n:ℝ)^3 by positivity) (sub_nonneg.mpr hp3)]
  refine ⟨?_,?_,?_⟩
  · rw [(bias_moment_formulas n hn x).2.2.1]
    exact div_le_div_of_nonneg_right hp.2 (by positivity)
  · rw [bias_moment_scale n 4 hn x,bias_raw_four]
    have h : 3*(n:ℝ)^2*biasP x^2+(n:ℝ)*biasP x*(1-6*biasP x)≤4*(n:ℝ)^2 := by
      nlinarith [mul_nonneg (show 0≤(n:ℝ) by positivity) (sq_nonneg (biasP x))]
    calc
      _ ≤ 4*(n:ℝ)^2/(n:ℝ)^4 := div_le_div_of_nonneg_right h (by positivity)
      _ = _ := by field_simp
  · rw [bias_moment_scale n 6 hn x,bias_raw_six]
    have hnp3 : (n:ℝ)*biasP x^3≤n := mul_le_of_le_one_right (by positivity) hp3
    have h : 15*(n:ℝ)^3*biasP x^3+(n:ℝ)^2*biasP x^2*(25-130*biasP x)+(n:ℝ)*biasP x*(1-30*biasP x+120*biasP x^2)≤161*(n:ℝ)^3 := by
      nlinarith [mul_nonneg (sq_nonneg (n:ℝ)) (pow_nonneg hp.1 3),
        mul_nonneg (show 0≤(n:ℝ) by positivity) (sq_nonneg (biasP x))]
    calc
      _ ≤ 161*(n:ℝ)^3/(n:ℝ)^6 := div_le_div_of_nonneg_right h (by positivity)
      _ = _ := by field_simp

def biasF (f : ℝ→ℝ) (hf : ContinuousOn f (Icc 0 1)) : C(I,ℝ) :=
  ⟨fun t => f t,hf.restrict⟩

def biasTaylor (f : ℝ→ℝ) (r : ℕ) (x y : ℝ) : ℝ :=
  taylorWithinEval f r (Icc 0 1) x y

theorem bias_taylor_eval (f : ℝ→ℝ) (r : ℕ) (x y : ℝ) :
    biasTaylor f r x y = ∑ j∈Finset.range (r+1),iteratedDerivWithin j f (Icc 0 1) x*(y-x)^j/(j.factorial:ℝ) := by
  rw [biasTaylor,taylor_within_apply]
  apply Finset.sum_congr rfl
  intro j _
  simp [smul_eq_mul]
  ring

theorem bias_taylor_remainder (f : ℝ→ℝ) (r : ℕ) (hf : ContDiffOn ℝ (r+1:ℕ) f (Icc 0 1)) (x y : I) :
    ∃ z : I, |(z:ℝ)-x|≤|(y:ℝ)-x| ∧
      f y-biasTaylor f r x y =
        iteratedDerivWithin (r+1) f (Icc 0 1) z*((y:ℝ)-x)^(r+1)/(r+1).factorial := by
  by_cases hxy : x=y
  · subst y
    refine ⟨x,by simp,?_⟩
    simp [biasTaylor,taylorWithinEval_self]
  let a := min (x:ℝ) (y:ℝ)
  let b := max (x:ℝ) (y:ℝ)
  have hab : a<b := min_lt_max.mpr (fun h=>hxy (Subtype.ext h))
  have hsub : Icc a b ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc (le_min x.2.1 y.2.1) (max_le x.2.2 y.2.2)
  have hsub' : Ioo a b ⊆ Ioo (0:ℝ) 1 := fun z hz=>⟨lt_of_le_of_lt (le_min x.2.1 y.2.1) hz.1,lt_of_lt_of_le hz.2 (max_le x.2.2 y.2.2)⟩
  have hdu : UniqueDiffOn ℝ (Icc (0:ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hd : DifferentiableOn ℝ (iteratedDerivWithin r f (Icc 0 1)) (Icc 0 1) :=
    hf.differentiableOn_iteratedDerivWithin (by exact_mod_cast Nat.lt_succ_self r) hdu
  let F := fun t:ℝ=>biasTaylor f r t y
  let F' := fun t:ℝ => ((r.factorial:ℝ)⁻¹*((y:ℝ)-t)^r)*iteratedDerivWithin (r+1) f (Icc 0 1) t
  let G := fun t:ℝ => ((y:ℝ)-t)^(r+1)
  let G' := fun t:ℝ => -((r:ℝ)+1)*((y:ℝ)-t)^r
  have hFc : ContinuousOn F (Icc a b) := (continuousOn_taylorWithinEval hdu hf.of_succ).mono hsub
  have hFd : ∀ t∈Ioo a b,HasDerivAt F (F' t) t := by
    intro t ht
    exact taylorWithinEval_hasDerivAt_Ioo (y:ℝ) zero_lt_one (hsub' ht) hf.of_succ (hd.mono Ioo_subset_Icc_self)
  have hGc : ContinuousOn G (Icc a b) := by dsimp [G]; fun_prop
  have hGd : ∀ t∈Ioo a b,HasDerivAt G (G' t) t := by
    intro t _
    convert ((hasDerivAt_const t (y:ℝ)).sub (hasDerivAt_id t)).pow (r+1) using 1
    simp [G']; ring
  obtain ⟨z,hz,h⟩ := exists_ratio_hasDerivAt_eq_ratio_slope F F' hab hFc hFd G G' hGc hGd
  have hzz : z∈Icc (0:ℝ) 1 := hsub (Ioo_subset_Icc_self hz)
  have hzy : (y:ℝ)-z≠0 := by
    intro he
    have he' : (y:ℝ)=z := sub_eq_zero.mp he
    rcases le_total (x:ℝ) (y:ℝ) with hl|hl
    · have := hz.2; dsimp [b] at this; rw [max_eq_right hl,he'] at this; linarith
    · have := hz.1; dsimp [a] at this; rw [min_eq_right hl,he'] at this; linarith
  refine ⟨⟨z,hzz⟩,?_,?_⟩
  · rcases le_total (x:ℝ) (y:ℝ) with hl|hl
    · have h1 : (x:ℝ)≤z := by have hh:=hz.1.le; dsimp [a] at hh; rwa [min_eq_left hl] at hh
      have h2 : z≤(y:ℝ) := by have hh:=hz.2.le; dsimp [b] at hh; rwa [max_eq_right hl] at hh
      rw [abs_of_nonneg (sub_nonneg.mpr h1),abs_of_nonneg (sub_nonneg.mpr hl)]
      linarith
    · have h1 : (y:ℝ)≤z := by have hh:=hz.1.le; dsimp [a] at hh; rwa [min_eq_right hl] at hh
      have h2 : z≤(x:ℝ) := by have hh:=hz.2.le; dsimp [b] at hh; rwa [max_eq_left hl] at hh
      rw [abs_of_nonpos (sub_nonpos.mpr h2),abs_of_nonpos (sub_nonpos.mpr hl)]
      linarith
  · have hr : (r.factorial:ℝ)≠0 := by exact_mod_cast Nat.factorial_ne_zero r
    have hr1 : (r:ℝ)+1≠0 := by positivity
    have hzpow : ((y:ℝ)-z)^r≠0 := pow_ne_zero _ hzy
    have heq : (f y-biasTaylor f r x y)*((r:ℝ)+1)*(r.factorial:ℝ)=
        iteratedDerivWithin (r+1) f (Icc 0 1) z*((y:ℝ)-x)^(r+1) := by
      dsimp [a,b,F,F',G,G'] at h
      rcases le_total (x:ℝ) (y:ℝ) with hl|hl
      · rw [min_eq_left hl,max_eq_right hl,sub_self,zero_pow (Nat.succ_ne_zero r),zero_sub] at h
        simp only [biasTaylor,taylorWithinEval_self] at h
        -- cancel common nonzero factor
        field_simp [hr] at h
        unfold biasTaylor
        linear_combination h
      · rw [min_eq_right hl,max_eq_left hl,sub_self,zero_pow (Nat.succ_ne_zero r),sub_zero] at h
        simp only [biasTaylor,taylorWithinEval_self] at h
        field_simp [hr] at h
        unfold biasTaylor
        linear_combination -h
    change f y-biasTaylor f r x y=iteratedDerivWithin (r+1) f (Icc 0 1) z*((y:ℝ)-x)^(r+1)/(r+1).factorial
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
    field_simp [hr,hr1]
    linear_combination heq

theorem bias_taylor_diff (f : ℝ→ℝ) (r : ℕ) (hf : ContDiffOn ℝ (r+1:ℕ) f (Icc 0 1)) (x y : I) :
    ∃ z : I, |(z:ℝ)-x|≤|(y:ℝ)-x| ∧
      f y-biasTaylor f (r+1) x y =
      (iteratedDerivWithin (r+1) f (Icc 0 1) z-iteratedDerivWithin (r+1) f (Icc 0 1) x)*
        ((y:ℝ)-x)^(r+1)/(r+1).factorial := by
  obtain ⟨z,hz,he⟩:=bias_taylor_remainder f r hf x y
  refine ⟨z,hz,?_⟩
  unfold biasTaylor at he ⊢
  rw [taylorWithinEval_succ]
  simp only [smul_eq_mul]
  rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ] at he ⊢
  linear_combination he

theorem bias_taylor_residual_bound (f : ℝ→ℝ) (r : ℕ) (heven : Even (r+1))
    (hf : ContDiffOn ℝ (r+1:ℕ) f (Icc 0 1)) (e : ℝ) (he : 0<e) :
    ∃ C : ℝ, 0≤C ∧ ∀ x y : I, |f y-biasTaylor f (r+1) x y|≤
      e*((y:ℝ)-x)^(r+1)+C*((y:ℝ)-x)^(r+3) := by
  let g := shapeTarget (r+1) f hf
  have hu := Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous g.continuous)
  obtain ⟨δ,hδ,hmod⟩ := hu e he
  refine ⟨2*‖g‖/δ^2,by positivity,?_⟩
  intro x y
  obtain ⟨z,hz,h⟩ := bias_taylor_diff f r hf x y
  rw [h,abs_div,abs_mul,← pow_abs,heven.pow_abs,Nat.abs_cast]
  have hf1 : (1:ℝ)≤(r+1).factorial := by exact_mod_cast Nat.factorial_pos (r+1)
  have hn : 0≤((y:ℝ)-x)^(r+1) := heven.pow_nonneg _
  have h1 : |iteratedDerivWithin (r+1) f (Icc 0 1) z-iteratedDerivWithin (r+1) f (Icc 0 1) x| *
        ((y:ℝ)-x)^(r+1)/(r+1).factorial ≤ |g z-g x| *((y:ℝ)-x)^(r+1) := by
    change |g z-g x| *((y:ℝ)-x)^(r+1)/_≤_
    exact div_le_self (mul_nonneg (abs_nonneg _) hn) hf1
  apply h1.trans
  by_cases hnear : |(y:ℝ)-x|<δ
  · have hd : dist z x<δ := by change dist (z:ℝ) (x:ℝ)<δ; rw [Real.dist_eq]; exact hz.trans_lt hnear
    have hsmall := hmod hd
    rw [Real.dist_eq] at hsmall
    have hterm : 0≤2*‖g‖/δ^2*((y:ℝ)-x)^(r+3) := by
      rw [show r+3=r+1+2 by omega,pow_add ((y:ℝ)-x) (r+1) 2]
      positivity
    linarith [mul_le_mul_of_nonneg_right hsmall.le hn]
  · have hg : |g z-g x|≤2*‖g‖ := by
      have hgz := g.norm_coe_le_norm z
      have hgx := g.norm_coe_le_norm x
      rw [Real.norm_eq_abs] at hgz hgx
      have ht := abs_sub_le (g z) 0 (g x)
      simp only [sub_zero,zero_sub,abs_neg] at ht
      linarith
    have hd : δ^2≤((y:ℝ)-x)^2 := by
      rw [← sq_abs ((y:ℝ)-x)]
      exact pow_le_pow_left₀ hδ.le (le_of_not_gt hnear) 2
    have hh : 2*‖g‖≤(2*‖g‖/δ^2)*((y:ℝ)-x)^2 := by
      calc
        _ = (2*‖g‖/δ^2)*δ^2 := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hd (by positivity)
    have hs := mul_le_mul_of_nonneg_right (hg.trans hh) hn
    rw [show r+3=r+1+2 by omega,pow_add ((y:ℝ)-x) (r+1) 2]
    nlinarith [mul_nonneg he.le hn]

def biasRem (n r : ℕ) (f : ℝ→ℝ) (x : I) : ℝ :=
  ∑ k : Fin (n+1), (f (bernstein.z k)-biasTaylor f r x (bernstein.z k))*bernstein n k x

theorem bias_rem_bound (n r : ℕ) (f : ℝ→ℝ) (e C : ℝ)
    (h : ∀ x y : I, |f y-biasTaylor f r x y|≤e*((y:ℝ)-x)^r+C*((y:ℝ)-x)^(r+2)) (x : I) :
    |biasRem n r f x|≤e*biasMoment n r x+C*biasMoment n (r+2) x := by
  unfold biasRem biasMoment
  rw [Finset.sum_range,Finset.sum_range]
  simp_rw [Finset.mul_sum,←Finset.sum_add_distrib]
  calc
    _ ≤ ∑ k : Fin (n+1), |(f (bernstein.z k)-biasTaylor f r x (bernstein.z k))*bernstein n k x| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro k _
      rw [abs_mul,abs_of_nonneg bernstein_nonneg]
      convert mul_le_mul_of_nonneg_right (h x (bernstein.z k)) (bernstein_nonneg (n:=n) (ν:=k) (x:=x)) using 1
      simp only [bernstein.z]
      ring

theorem bias_rem_uniform (r d : ℕ) (hr : r=1 ∧ d=1 ∨ r=3 ∧ d=2)
    (f : ℝ→ℝ) (hf : ContDiffOn ℝ (r+1:ℕ) f (Icc 0 1)) :
    ∀ ε>0, ∃ N : ℕ, ∀ n≥N, ∀ x : I, |(n:ℝ)^d*biasRem n (r+1) f x|<ε := by
  intro ε hε
  have heven : Even (r+1) := by rcases hr with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  obtain ⟨C,hC,hrem⟩ := bias_taylor_residual_bound f r heven hf (ε/8) (by positivity)
  obtain ⟨N,hN⟩ := exists_nat_gt (322*C/ε)
  refine ⟨max 1 N,?_⟩
  intro n hn x
  have hn0 : n≠0 := by omega
  have hnpos : 0<(n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
  have hlarge : 322*C/ε<(n:ℝ) := hN.trans_le (by exact_mod_cast ((le_max_right 1 N).trans hn))
  have hs : 161*C/(n:ℝ)<ε/2 := by
    apply (div_lt_iff₀ hnpos).mpr
    have := (div_lt_iff₀ hε).mp hlarge
    nlinarith
  have hb := bias_rem_bound n (r+1) f (ε/8) C hrem x
  have hM := bias_moment_even_bounds n hn0 x
  have hm : biasMoment n (r+1) x≤4/(n:ℝ)^d := by
    rcases hr with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · simpa using hM.1.trans (div_le_div_of_nonneg_right (by norm_num : (1:ℝ)≤4) hnpos.le)
    · exact hM.2.1
  have hm' : biasMoment n (r+1+2) x≤161/(n:ℝ)^(d+1) := by
    rcases hr with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact hM.2.1.trans (div_le_div_of_nonneg_right (by norm_num : (4:ℝ)≤161) (by positivity))
    · exact hM.2.2
  rw [abs_mul,abs_of_nonneg (by positivity : 0≤(n:ℝ)^d)]
  calc
    _ ≤ (n:ℝ)^d*((ε/8)*biasMoment n (r+1) x+C*biasMoment n (r+1+2) x) := mul_le_mul_of_nonneg_left hb (by positivity)
    _ ≤ (n:ℝ)^d*((ε/8)*(4/(n:ℝ)^d)+C*(161/(n:ℝ)^(d+1))) := by gcongr
    _ = ε/2+161*C/(n:ℝ) := by rw [pow_succ]; field_simp; ring
    _ < ε := by linarith

theorem bias_taylor_expectation (n r : ℕ) (f : ℝ→ℝ) (hf : ContinuousOn f (Icc 0 1)) (x : I) :
    bernsteinApproximation n (biasF f hf) x-biasRem n r f x =
      ∑ j∈Finset.range (r+1),iteratedDerivWithin j f (Icc 0 1) x/(j.factorial:ℝ)*biasMoment n j x := by
  rw [bernsteinApproximation.apply,biasRem]
  simp only [smul_eq_mul,biasF,ContinuousMap.coe_mk,← Finset.sum_sub_distrib]
  have hs : (∑ k : Fin (n+1),(bernstein n k x*f (bernstein.z k) -
    (f (bernstein.z k)-biasTaylor f r x (bernstein.z k))*bernstein n k x))=
      ∑ k : Fin (n+1),biasTaylor f r x (bernstein.z k)*bernstein n k x := by
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [hs]
  simp only [bias_taylor_eval,biasMoment,Finset.sum_range,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro j _
  simp only [bernstein.z]
  ring

def biasA1 (f : ℝ→ℝ) (x : I) : ℝ := biasP x*iteratedDerivWithin 2 f (Icc 0 1) x/2
def biasA2 (f : ℝ→ℝ) (x : I) : ℝ :=
  biasP x*(1-2*(x:ℝ))*iteratedDerivWithin 3 f (Icc 0 1) x/6+
  biasP x^2*iteratedDerivWithin 4 f (Icc 0 1) x/8
def biasA3 (f : ℝ→ℝ) (x : I) : ℝ :=
  biasP x*(1-6*biasP x)*iteratedDerivWithin 4 f (Icc 0 1) x/24

theorem bias_taylor_two_identity (n : ℕ) (hn : n≠0) (f : ℝ→ℝ) (hf : ContinuousOn f (Icc 0 1)) (x : I) :
    (n:ℝ)*(bernsteinApproximation n (biasF f hf) x-f x)-biasA1 f x=(n:ℝ)*biasRem n 2 f x := by
  have h := bias_taylor_expectation n 2 f hf x
  have hm := bias_moment_formulas n hn x
  norm_num [Finset.sum_range_succ,hm.1,hm.2.1,hm.2.2.1,biasA1,iteratedDerivWithin_zero] at h
  have hN : (n:ℝ)≠0 := by exact_mod_cast hn
  unfold biasA1
  field_simp [hN] at h ⊢
  linear_combination h

theorem bias_taylor_four_identity (n : ℕ) (hn : n≠0) (f : ℝ→ℝ) (hf : ContinuousOn f (Icc 0 1)) (x : I) :
    (n:ℝ)^2*(bernsteinApproximation n (biasF f hf) x-f x-biasA1 f x/n)-biasA2 f x=
      (n:ℝ)^2*biasRem n 4 f x+biasA3 f x/n := by
  have h := bias_taylor_expectation n 4 f hf x
  have hm := bias_moment_formulas n hn x
  norm_num [Finset.sum_range_succ,hm.1,hm.2.1,hm.2.2.1,hm.2.2.2.1,hm.2.2.2.2,iteratedDerivWithin_zero] at h
  have hN : (n:ℝ)≠0 := by exact_mod_cast hn
  unfold biasA1 biasA2 biasA3
  field_simp [hN] at h ⊢
  linear_combination 8*h

theorem bias_voronovskaya (f : ℝ→ℝ) (hf : ContDiffOn ℝ 2 f (Icc 0 1)) :
    ∀ ε>0, ∃ N : ℕ, ∀ n≥N, ∀ x : I,
      |(n:ℝ)*(bernsteinApproximation n (biasF f hf.continuousOn) x-f x)-biasA1 f x|<ε := by
  intro ε hε
  obtain ⟨N,hN⟩:=bias_rem_uniform 1 1 (Or.inl ⟨rfl,rfl⟩) f (by simpa using hf) ε hε
  refine ⟨max 1 N,fun n hn x=>?_⟩
  rw [bias_taylor_two_identity n (by omega)]
  simpa using hN n ((le_max_right _ _).trans hn) x

/-- Math Workspace anchor: h-555ba0e1c5847eba
在真实闭区间 C² 假设下 n(B_n f−f) 一致趋于 p f″/2；C⁴ 时 n²(B_n f−f−A₁/n) 一致趋于 p(1−2x)f‴/6+p²f⁽⁴⁾/8，所有边界单侧导数使用 iteratedDerivWithin。 -/
theorem bias_voronovskaya_order_four (f : ℝ→ℝ) (hf : ContDiffOn ℝ 4 f (Icc 0 1)) :
    ∀ ε>0, ∃ N : ℕ, ∀ n≥N, ∀ x : I,
      |(n:ℝ)^2*(bernsteinApproximation n (biasF f hf.continuousOn) x-f x-biasA1 f x/n)-biasA2 f x|<ε := by
  intro ε hε
  obtain ⟨N,hN⟩:=bias_rem_uniform 3 2 (Or.inr ⟨rfl,rfl⟩) f (by simpa using hf) (ε/2) (by positivity)
  let g := shapeTarget 4 f (by simpa using hf)
  obtain ⟨M,hM⟩ := exists_nat_gt (2*‖g‖/ε)
  refine ⟨max (max 1 N) M,?_⟩
  intro n hn x
  have hn0 : n≠0 := by omega
  have hn' : 0<(n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
  rw [bias_taylor_four_identity n hn0]
  have hm1 := hN n (by omega) x
  have hA3 : |biasA3 f x|≤‖g‖ := by
    have hp := bias_p_bounds x
    have hgg := g.norm_coe_le_norm x
    rw [Real.norm_eq_abs] at hgg
    unfold biasA3
    rw [abs_div,abs_mul,abs_mul,abs_of_nonneg hp.1,abs_of_nonneg (by norm_num : (0:ℝ)≤24)]
    have hpA : |1-6*biasP x|≤5 := by apply abs_le.mpr; constructor <;> linarith [hp.1,hp.2]
    calc
      _ ≤ 1*5*‖g‖/24 := by
        apply div_le_div_of_nonneg_right _ (by norm_num)
        gcongr
        · exact hp.2
        · exact hgg
      _ ≤ _ := by linarith [norm_nonneg g]
  have hlarge : (2*‖g‖/ε)<(n:ℝ) := hM.trans_le (by exact_mod_cast ((le_max_right _ _).trans hn))
  have hsm : ‖g‖/(n:ℝ)<ε/2 := by
    apply (div_lt_iff₀ hn').mpr
    nlinarith [(div_lt_iff₀ hε).mp hlarge]
  have hterm : |biasA3 f x/(n:ℝ)|<ε/2 := by
    rw [abs_div,abs_of_nonneg hn'.le]
    exact (div_le_div_of_nonneg_right hA3 hn'.le).trans_lt hsm
  exact (abs_add_le _ _).trans_lt (by linarith)

def biasPMap : C(I,ℝ) := identity_map-square_map

theorem bias_pmap_apply (x : I) : biasPMap x=biasP x := by
  simp [biasPMap,identity_map,square_map,biasP]
  ring

theorem bias_operator_add (n : ℕ) (f g : C(I,ℝ)) :
    bernsteinApproximation n (f+g)=bernsteinApproximation n f+bernsteinApproximation n g := by
  ext x
  simp [bernsteinApproximation.apply,smul_eq_mul,mul_add,Finset.sum_add_distrib]

theorem bias_operator_smul (n : ℕ) (c : ℝ) (f : C(I,ℝ)) :
    bernsteinApproximation n (c • f)=c • bernsteinApproximation n f := by
  ext x
  simp [bernsteinApproximation.apply,smul_eq_mul,Finset.mul_sum,mul_left_comm]

theorem bias_operator_sub (n : ℕ) (f g : C(I,ℝ)) :
    bernsteinApproximation n (f-g)=bernsteinApproximation n f-bernsteinApproximation n g := by
  ext x
  simp [bernsteinApproximation.apply,smul_eq_mul,mul_sub,Finset.sum_sub_distrib]

theorem bias_operator_const (n : ℕ) (c : ℝ) :
    bernsteinApproximation n (ContinuousMap.const I c)=ContinuousMap.const I c := by
  ext x
  simp [bernsteinApproximation.apply,smul_eq_mul,←Finset.sum_mul,bernstein.probability]

theorem bias_operator_max (n : ℕ) (f : C(I,ℝ)) (x : I) (h : ∀ y : I, f y≤f x) :
    bernsteinApproximation n f x≤f x := by
  rw [bernsteinApproximation.apply]
  simp only [smul_eq_mul]
  calc
    _ ≤ ∑ k : Fin (n+1),bernstein n k x*f x :=
      Finset.sum_le_sum fun k _=>mul_le_mul_of_nonneg_left (h (bernstein.z k)) bernstein_nonneg
    _ = _ := by rw [← Finset.sum_mul,bernstein.probability,one_mul]

theorem bias_pmap_error (n : ℕ) (hn : n≠0) (x : I) :
    bernsteinApproximation n biasPMap x-biasPMap x= -biasP x/n := by
  rw [biasPMap,bias_operator_sub,ContinuousMap.sub_apply,bernstein_identity hn,bernstein_square hn]
  simp [identity_map,square_map,biasP]
  ring

def biasAffine (f : C(I,ℝ)) : C(I,ℝ) :=
  ContinuousMap.const I (f 0)+(f 1-f 0) • identity_map

theorem bias_affine_eval (f : C(I,ℝ)) (x : I) :
    biasAffine f x=f 0+(f 1-f 0)*(x:ℝ) := by
  simp [biasAffine,identity_map,smul_eq_mul]

theorem bias_affine_reproduced (n : ℕ) (hn : n≠0) (a b : ℝ) :
    bernsteinApproximation n (ContinuousMap.const I a+b • identity_map)=ContinuousMap.const I a+b • identity_map := by
  have hi : bernsteinApproximation n identity_map=identity_map := by ext x; exact bernstein_identity hn x
  rw [bias_operator_add,bias_operator_const,bias_operator_smul,hi]

theorem bias_saturation_positive (g : C(I,ℝ)) (hg0 : g 0=0) (hg1 : g 1=0) (x : I) (hx : 0<g x) :
    ∃ c>0, ∀ n : ℕ, n≠0 → c/(n:ℝ)≤‖bernsteinApproximation n g-g‖ := by
  let e := g x/2
  have he : 0<e := by dsimp [e]; positivity
  let h := g-e • biasPMap
  have hhx : 0<h x := by
    change 0<g x-e*biasPMap x
    rw [bias_pmap_apply]
    have hh:=bias_p_bounds x
    have := mul_le_mul_of_nonneg_left hh.2 he.le
    dsimp [e] at this ⊢
    linarith
  obtain ⟨y,_,hy0'⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty h.continuous.continuousOn
  have hy : ∀ z : I, h z≤h y := fun z=>hy0' (mem_univ z)
  have hy0 : 0<h y := hhx.trans_le (hy x)
  have hyne0 : y≠0 := by
    intro heq
    subst y
    change 0<g 0-e*biasPMap 0 at hy0
    rw [hg0,bias_pmap_apply] at hy0
    norm_num [biasP] at hy0
  have hyne1 : y≠1 := by
    intro heq
    subst y
    change 0<g 1-e*biasPMap 1 at hy0
    rw [hg1,bias_pmap_apply] at hy0
    norm_num [biasP] at hy0
  have hp : 0<biasP y := by
    unfold biasP
    apply mul_pos
    · exact lt_of_le_of_ne y.2.1 (fun h=>hyne0 (Subtype.ext h.symm))
    · exact sub_pos.mpr (lt_of_le_of_ne y.2.2 (fun h=>hyne1 (Subtype.ext h)))
  refine ⟨e*biasP y,mul_pos he hp,?_⟩
  intro n hn
  have hmax := bias_operator_max n h y hy
  dsimp [h] at hmax
  rw [bias_operator_sub,bias_operator_smul,ContinuousMap.sub_apply,ContinuousMap.smul_apply] at hmax
  change bernsteinApproximation n g y-e*bernsteinApproximation n biasPMap y≤g y-e*biasPMap y at hmax
  have hpE:=bias_pmap_error n hn y
  have herr : bernsteinApproximation n g y-g y≤ -(e*biasP y/(n:ℝ)) := by
    linear_combination hmax + e*hpE
  have hb := (bernsteinApproximation n g-g).norm_coe_le_norm y
  rw [ContinuousMap.sub_apply,Real.norm_eq_abs] at hb
  exact (show e*biasP y/n≤|bernsteinApproximation n g y-g y| by
    linarith [neg_le_abs (bernsteinApproximation n g y-g y)]).trans hb

/-- Math Workspace anchor: h-68af2c17542a058e
每个真实连续非仿射 f 都有同一个 c_f>0，使所有 n≥1 的实际 sup 范数误差≥c_f/n；n·误差趋零当且仅当 f 仿射。 -/
theorem bias_saturation (f : C(I,ℝ)) (hf : ¬∃ a b : ℝ, ∀ x : I, f x=a+b*(x:ℝ)) :
    ∃ c>0, ∀ n : ℕ, n≠0 → c/(n:ℝ)≤‖bernsteinApproximation n f-f‖ := by
  let g := f-biasAffine f
  have hg0 : g 0=0 := by simp [g,bias_affine_eval]
  have hg1 : g 1=0 := by simp [g,bias_affine_eval]
  have hg : ∃ x : I, g x≠0 := by
    by_contra! hh
    apply hf
    refine ⟨f 0,f 1-f 0,fun x=>?_⟩
    simpa [g,bias_affine_eval,sub_eq_zero] using hh x
  obtain ⟨x,hx⟩:=hg
  have hnorm (n : ℕ) (hn : n≠0) : ‖bernsteinApproximation n g-g‖=‖bernsteinApproximation n f-f‖ := by
    congr 1
    dsimp [g]
    rw [bias_operator_sub,biasAffine,bias_affine_reproduced n hn]
    abel
  rcases lt_or_gt_of_ne hx with hneg|hpos
  · let G := (-1:ℝ) • g
    have hG0 : G 0=0 := by simp [G,hg0]
    have hG1 : G 1=0 := by simp [G,hg1]
    have hGx : 0<G x := by simpa [G] using (neg_pos.mpr hneg)
    obtain ⟨c,hc,hh⟩:=bias_saturation_positive G hG0 hG1 x hGx
    refine ⟨c,hc,fun n hn=>?_⟩
    have h := hh n hn
    dsimp [G] at h
    rw [bias_operator_smul,← smul_sub,norm_smul,Real.norm_eq_abs,abs_neg,abs_one,one_mul,hnorm n hn] at h
    exact h
  · obtain ⟨c,hc,hh⟩:=bias_saturation_positive g hg0 hg1 x hpos
    exact ⟨c,hc,fun n hn=>by rw [← hnorm n hn]; exact hh n hn⟩

theorem bias_saturation_iff (f : C(I,ℝ)) :
    (∀ ε>0, ∃ N : ℕ, ∀ n≥N,(n:ℝ)*‖bernsteinApproximation n f-f‖<ε) ↔
      ∃ a b : ℝ, ∀ x : I, f x=a+b*(x:ℝ) := by
  constructor
  · intro h
    by_contra hf
    obtain ⟨c,hc,hb⟩:=bias_saturation f hf
    obtain ⟨N,hN⟩:=h c hc
    let n:=max 1 N
    have hn : n≠0 := by dsimp [n]; omega
    have hh := hN n (le_max_right _ _)
    have he := (div_le_iff₀ (show 0<(n:ℝ) by exact_mod_cast Nat.pos_of_ne_zero hn)).mp (hb n hn)
    linarith
  · rintro ⟨a,b,h⟩ ε hε
    have he : f=ContinuousMap.const I a+b • identity_map := by ext x; simpa [identity_map,smul_eq_mul] using h x
    refine ⟨1,fun n hn=>?_⟩
    rw [he,bias_affine_reproduced n (by omega),sub_self,norm_zero,mul_zero]
    exact hε

def biasExtrap (n : ℕ) (f : C(I,ℝ)) : C(I,ℝ) :=
  (2:ℝ) • bernsteinApproximation (2*n) f-bernsteinApproximation n f

theorem bias_extrap_eval (n : ℕ) (f : C(I,ℝ)) (x : I) :
    biasExtrap n f x=2*bernsteinApproximation (2*n) f x-bernsteinApproximation n f x := rfl

theorem bias_extrap_uniform_order_two (f : ℝ→ℝ) (hf : ContDiffOn ℝ 2 f (Icc 0 1)) :
    ∀ ε>0, ∃ N : ℕ, ∀ n≥N, ∀ x : I, |(n:ℝ)*(biasExtrap n (biasF f hf.continuousOn) x-f x)|<ε := by
  intro ε hε
  obtain ⟨N,hN⟩:=bias_voronovskaya f hf (ε/2) (by positivity)
  refine ⟨N,fun n hn x=>?_⟩
  have h1:=hN n hn x
  have h2:=hN (2*n) (by omega) x
  rw [bias_extrap_eval]
  push_cast at h2
  have he : (n:ℝ)*(2*bernsteinApproximation (2*n) (biasF f hf.continuousOn) x-bernsteinApproximation n (biasF f hf.continuousOn) x-f x)=
      (2*(n:ℝ)*(bernsteinApproximation (2*n) (biasF f hf.continuousOn) x-f x)-biasA1 f x)-
      ((n:ℝ)*(bernsteinApproximation n (biasF f hf.continuousOn) x-f x)-biasA1 f x) := by ring
  rw [he]
  exact (abs_sub _ _).trans_lt (by linarith)

/-- Math Workspace anchor: h-35bb9acd226a2edf
真实 E_n=2B_{2n}−B_n 仅使用细网格，C² 误差一致 o(1/n)，C⁴ 的 n² 误差一致趋于−A₂/2；端点及任意实系数二次函数精确再现。 -/
theorem bias_extrap_uniform_order_four (f : ℝ→ℝ) (hf : ContDiffOn ℝ 4 f (Icc 0 1)) :
    ∀ ε>0, ∃ N : ℕ, ∀ n≥N, ∀ x : I, |(n:ℝ)^2*(biasExtrap n (biasF f hf.continuousOn) x-f x)+biasA2 f x/2|<ε := by
  intro ε hε
  obtain ⟨N,hN⟩:=bias_voronovskaya_order_four f hf (ε/2) (by positivity)
  refine ⟨max 1 N,fun n hn x=>?_⟩
  have h1:=hN n (by omega) x
  have h2:=hN (2*n) (by omega) x
  push_cast at h2
  have hn0 : (n:ℝ)≠0 := by exact_mod_cast (show n≠0 by omega)
  rw [bias_extrap_eval]
  have he : (n:ℝ)^2*(2*bernsteinApproximation (2*n) (biasF f hf.continuousOn) x-bernsteinApproximation n (biasF f hf.continuousOn) x-f x)+biasA2 f x/2=
      ( (2*(n:ℝ))^2*(bernsteinApproximation (2*n) (biasF f hf.continuousOn) x-f x-biasA1 f x/(2*(n:ℝ)))-biasA2 f x )/2-
      ((n:ℝ)^2*(bernsteinApproximation n (biasF f hf.continuousOn) x-f x-biasA1 f x/n)-biasA2 f x) := by field_simp [hn0]; ring
  rw [he]
  apply (abs_sub _ _).trans_lt
  rw [abs_div,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
  linarith

theorem bias_extrap_reproduce (n : ℕ) (hn : n≠0) (a b c : ℝ) (x : I) :
    biasExtrap n (ContinuousMap.const I a+b • identity_map+c • square_map) x=a+b*(x:ℝ)+c*(x:ℝ)^2 := by
  have h2 : 2*n≠0 := by omega
  have hN : (n:ℝ)≠0 := by exact_mod_cast hn
  rw [bias_extrap_eval]
  simp only [bias_operator_add,bias_operator_smul,bias_operator_const,ContinuousMap.add_apply,ContinuousMap.const_apply,ContinuousMap.smul_apply,
    smul_eq_mul,bernstein_identity h2,bernstein_identity hn,bernstein_square h2,bernstein_square hn]
  push_cast
  field_simp [hN]
  ring

theorem bias_extrap_endpoints (n : ℕ) (hn : n≠0) (f : C(I,ℝ)) :
    biasExtrap n f 0=f 0 ∧ biasExtrap n f 1=f 1 := by
  have h2 : 2*n≠0 := by omega
  constructor <;> rw [bias_extrap_eval] <;> simp [bernsteinApproximation.apply_one hn,bernsteinApproximation.apply_one h2] <;> ring

theorem bias_grid_nested (n : ℕ) (hn : n≠0) (k : Fin (n+1)) :
    ∃ j : Fin (2*n+1), bernstein.z j=bernstein.z k := by
  refine ⟨⟨2*(k:ℕ),by have h:=k.is_le; omega⟩,Subtype.ext ?_⟩
  simp only [bernstein.z,Nat.cast_mul,Nat.cast_ofNat]
  have hN : (n:ℝ)≠0 := by exact_mod_cast hn
  field_simp [hN]

def biasRamp (n : ℕ) (t : ℝ) : ℝ := max (1-2*(n:ℝ)*t) 0

def biasRampMap (n : ℕ) : C(I,ℝ) :=
  ⟨fun t=>biasRamp n t,by unfold biasRamp; fun_prop⟩

theorem bias_ramp_shape (n : ℕ) :
    (∀ t∈Icc (0:ℝ) 1,0≤biasRamp n t) ∧ AntitoneOn (biasRamp n) (Icc 0 1) ∧
      ConvexOn ℝ (Icc 0 1) (biasRamp n) := by
  refine ⟨fun t _=>le_max_right _ _,?_,?_⟩
  · intro u _ v _ huv
    unfold biasRamp
    gcongr
  · refine ⟨convex_Icc _ _,?_⟩
    intro u hu v hv a b ha hb hab
    unfold biasRamp
    apply max_le
    · have h1 := mul_le_mul_of_nonneg_left (le_max_left (1-2*(n:ℝ)*u) 0) ha
      have h2 := mul_le_mul_of_nonneg_left (le_max_left (1-2*(n:ℝ)*v) 0) hb
      simp only [smul_eq_mul]
      nlinarith
    · simp only [smul_eq_mul]
      positivity

theorem bias_ramp_samples (n j : ℕ) (hn : n≠0) (hj : 0<j) (_hjn : j≤2*n) :
    biasRamp n ((j:ℝ)/n)=0 ∧ biasRamp n ((j:ℝ)/(2*n:ℕ))=0 := by
  have hN : 0<(n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hJ : 1≤(j:ℝ) := by exact_mod_cast hj
  unfold biasRamp
  push_cast
  constructor <;> apply max_eq_right <;> field_simp <;> nlinarith

theorem bias_ramp_operator (n m : ℕ) (hn : n≠0) (hm : m=n ∨ m=2*n) (x : I) :
    bernsteinApproximation m (biasRampMap n) x=(1-(x:ℝ))^m := by
  rw [bernsteinApproximation.apply,Fin.sum_univ_succ]
  simp only [smul_eq_mul]
  have h0 : biasRampMap n (bernstein.z (0:Fin (m+1)))=1 := by simp [biasRampMap,biasRamp]
  rw [h0,mul_one]
  have hz : (∑ i : Fin m,bernstein m (i.succ:ℕ) x*biasRampMap n (bernstein.z i.succ))=0 := by
    apply Finset.sum_eq_zero
    intro i _
    have hj : 0<(i.succ:ℕ) := by simp
    have hjn : (i.succ:ℕ)≤2*n := by have hh:=i.succ.is_le; omega
    have h := bias_ramp_samples n (i.succ:ℕ) hn hj hjn
    have hh : biasRampMap n (bernstein.z i.succ)=0 := by
      rcases hm with rfl|rfl
      · simpa only [bernstein.z,biasRampMap,ContinuousMap.coe_mk] using h.1
      · simpa only [bernstein.z,biasRampMap,ContinuousMap.coe_mk] using h.2
    rw [hh,mul_zero]
  rw [hz,add_zero]
  simp [bernstein_apply]

theorem bias_ramp_extrap (n : ℕ) (hn : n≠0) (x : I) :
    biasExtrap n (biasRampMap n) x=2*(1-(x:ℝ))^(2*n)-(1-(x:ℝ))^n := by
  rw [bias_extrap_eval,bias_ramp_operator n (2*n) hn (Or.inr rfl),bias_ramp_operator n n hn (Or.inl rfl)]

theorem bias_negative_point (n : ℕ) (hn : n≠0) :
    ∃ x : I, 0<(x:ℝ) ∧ (x:ℝ)<1 ∧ (1-(x:ℝ))^n=1/4 := by
  have hc : ContinuousOn (fun t:ℝ=>(1-t)^n) (Icc 0 1) := by fun_prop
  have hzero : (1-(1:ℝ))^n=0 := by simp [zero_pow hn]
  have hone : (1-(0:ℝ))^n=1 := by simp
  have hIV := intermediate_value_Icc' (show (0:ℝ)≤1 by norm_num) hc
  have hq : (1/4:ℝ)∈Icc ((1-(1:ℝ))^n) ((1-(0:ℝ))^n) := by rw [hzero,hone]; constructor <;> norm_num
  obtain ⟨x,hx,h⟩:=hIV hq
  refine ⟨⟨x,hx⟩,?_,?_,h⟩
  · apply lt_of_le_of_ne hx.1
    intro he
    subst x
    norm_num at h
  · apply lt_of_le_of_ne hx.2
    intro he
    subst x
    norm_num [zero_pow hn] at h

/-- Math Workspace anchor: h-2cd5b8b2633511cd
每个固定 n≥1，实际非负、单调不增且凸的 g_n(t)=max(1−2nt,0)，E_n g_n(x)=2(1−x)^{2n}−(1−x)^n，在原条件 0<(1−x)^n<1/2 下负，存在内点精确为−1/8。 -/
theorem bias_ramp_not_positive (n : ℕ) (hn : n≠0) :
    ∃ x : I, 0<(x:ℝ) ∧ (x:ℝ)<1 ∧ biasExtrap n (biasRampMap n) x= -1/8 := by
  obtain ⟨x,h0,h1,hq⟩:=bias_negative_point n hn
  refine ⟨x,h0,h1,?_⟩
  rw [bias_ramp_extrap n hn,show 2*n=n*2 by omega,pow_mul,hq]
  norm_num

/-- Math Workspace anchor: h-012c253dd116681e
每个在实际闭区间 C² 且凸的 f，真实 Bernstein 偏差在0与‖f″‖∞ p/(2n)之间；非仿射平方函数在中点精确达1/(4n)，其真实二阶导数 sup 范数=2。 -/
theorem bias_convex_second_error (n : ℕ) (hn : n≠0) (f : ℝ→ℝ) (hf : ContDiffOn ℝ 2 f (Icc 0 1))
    (hconv : ConvexOn ℝ (Icc 0 1) f) (x : I) :
    0≤bernsteinApproximation n (biasF f hf.continuousOn) x-f x ∧
      bernsteinApproximation n (biasF f hf.continuousOn) x-f x≤
        ‖shapeTarget 2 f (by simpa using hf)‖*biasP x/(2*(n:ℝ)) := by
  refine ⟨?_,?_⟩
  · have h := shape_jensen_lower n (Nat.pos_of_ne_zero hn) f hconv x
    rw [shape_approx_continuousMap n f hf.continuousOn] at h
    exact sub_nonneg.mpr h
  · let g := shapeTarget 2 f (by simpa using hf)
    have hM : ∀ y : I, f y-biasTaylor f 1 x y≤‖g‖*((y:ℝ)-x)^2/2 := by
      intro y
      obtain ⟨z,_,h⟩:=bias_taylor_remainder f 1 (by simpa using hf) x y
      rw [h]
      have hg:=g.norm_coe_le_norm z
      have hgz : iteratedDerivWithin 2 f (Icc 0 1) z≤‖g‖ := by
        exact le_trans (le_abs_self _) (by simpa [g,shapeTarget,Real.norm_eq_abs] using hg)
      norm_num
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hgz (sq_nonneg _)) (by norm_num)
    have hR : biasRem n 1 f x≤‖g‖/2*biasMoment n 2 x := by
      unfold biasRem biasMoment
      rw [Finset.sum_range,Finset.mul_sum]
      apply Finset.sum_le_sum
      intro k _
      have hh := mul_le_mul_of_nonneg_right (hM (bernstein.z k)) (bernstein_nonneg (x:=x) (n:=n) (ν:=k))
      convert hh using 1
      simp only [bernstein.z]
      ring
    have h := bias_taylor_expectation n 1 f hf.continuousOn x
    have hm := bias_moment_formulas n hn x
    norm_num [Finset.sum_range_succ,hm.1,hm.2.1,iteratedDerivWithin_zero] at h
    rw [hm.2.2.1] at hR
    change _≤‖g‖*biasP x/(2*(n:ℝ))
    linarith [show ‖g‖/2*(biasP x/(n:ℝ))=‖g‖*biasP x/(2*(n:ℝ)) by ring]

theorem bias_square_derivative : ∀ x : I, iteratedDerivWithin 2 (fun t:ℝ=>t^2) (Icc 0 1) x=2 := by
  intro x
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one) (by fun_prop) x.2,
    iteratedDeriv_pow]
  norm_num [Nat.descFactorial]

theorem bias_convex_square_sharp (n : ℕ) (hn : n≠0) :
    (ConvexOn ℝ (Icc (0:ℝ) 1) (fun t=>t^2)) ∧
    (¬∃ a b : ℝ,∀ x : I,(x:ℝ)^2=a+b*(x:ℝ)) ∧
    bernsteinApproximation n square_map midpoint-square_map midpoint=1/(4*(n:ℝ)) := by
  refine ⟨(show Even 2 by decide).convexOn_pow.subset (subset_univ _) (convex_Icc _ _),?_,?_⟩
  · rintro ⟨a,b,h⟩
    have h0 := h 0; have h1 := h 1; have hp := h midpoint
    norm_num [midpoint] at h0 h1 hp
    linarith
  · rw [bernstein_square hn]
    simp [square_map,midpoint]
    ring

def biasTent : C(I,ℝ) :=
  ⟨fun t=>min (t:ℝ) (1-(t:ℝ)),by fun_prop⟩

/-- Math Workspace anchor: h-368d283b3a4f735e
折角 min(t,1−t) 的真实一致误差≥1/(4n)，实际 h=g−p 在中点取最大1/4，不要求尖点导数。 -/
theorem bias_tent_lower (n : ℕ) (hn : n≠0) :
    1/(4*(n:ℝ))≤‖bernsteinApproximation n biasTent-biasTent‖ := by
  let g := biasTent-biasPMap
  have hg : ∀ x : I, g x≤g midpoint := by
    intro x
    have hmid : g midpoint=1/4 := by norm_num [g,biasTent,bias_pmap_apply,biasP,midpoint]
    rw [hmid]
    change min (x:ℝ) (1-(x:ℝ))-biasPMap x≤_
    rw [bias_pmap_apply]
    unfold biasP
    by_cases hx : (x:ℝ)≤1/2
    · rw [min_eq_left (by linarith)]
      nlinarith [mul_nonneg x.2.1 (show 0≤(1/2:ℝ)-(x:ℝ) by linarith),sq_nonneg ((x:ℝ)-1/2)]
    · rw [min_eq_right (by linarith)]
      nlinarith [mul_nonneg (show 0≤1-(x:ℝ) by linarith [x.2.2]) (show 0≤(x:ℝ)-1/2 by linarith)]
  have hmax := bias_operator_max n g midpoint hg
  dsimp [g] at hmax
  rw [bias_operator_sub,ContinuousMap.sub_apply] at hmax
  change bernsteinApproximation n biasTent midpoint-bernsteinApproximation n biasPMap midpoint≤
    biasTent midpoint-biasPMap midpoint at hmax
  have hp := bias_pmap_error n hn midpoint
  have he : bernsteinApproximation n biasTent midpoint-biasTent midpoint≤ -1/(4*(n:ℝ)) := by
    have hP : biasP midpoint=1/4 := by norm_num [biasP,midpoint]
    rw [hP,show -(1/4:ℝ)/(n:ℝ)= -1/(4*(n:ℝ)) by ring] at hp
    linarith
  have h := (bernsteinApproximation n biasTent-biasTent).norm_coe_le_norm midpoint
  rw [ContinuousMap.sub_apply,Real.norm_eq_abs] at h
  rw [neg_div] at he
  exact (show 1/(4*(n:ℝ))≤ -(bernsteinApproximation n biasTent midpoint-biasTent midpoint) by linarith).trans ((neg_le_abs _).trans h)

def biasPower (r : ℕ) : C(I,ℝ) := ⟨fun x=>(x:ℝ)^r,continuous_subtype_val.pow _⟩

theorem bias_power_expectation (n r : ℕ) (x : I) :
    bernsteinApproximation n (biasPower r) x =
      ∑ j∈Finset.range (r+1),(r.choose j:ℝ)*(x:ℝ)^(r-j)*biasMoment n j x := by
  rw [bernsteinApproximation.apply]
  simp only [biasPower,ContinuousMap.coe_mk,smul_eq_mul,biasMoment,Finset.sum_range,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  have h : ((bernstein.z k: I):ℝ)=((k:ℝ)/n-(x:ℝ))+(x:ℝ) := by simp [bernstein.z]
  rw [h,add_pow,Finset.mul_sum,Finset.sum_range]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem bias_cube_exact (n : ℕ) (hn : n≠0) (x : I) :
    bernsteinApproximation n (biasPower 3) x=(x:ℝ)^3+3*(x:ℝ)*biasP x/n+biasP x*(1-2*(x:ℝ))/(n:ℝ)^2 := by
  rw [bias_power_expectation]
  have hm := bias_moment_formulas n hn x
  norm_num [Finset.sum_range_succ,Nat.choose,hm.1,hm.2.1,hm.2.2.1,hm.2.2.2.1]
  ring

/-- Math Workspace anchor: h-bd2267a826530ac8
真实三次函数 E_n f−f=−x(1−x)(1−2x)/(2n²)，左半内负、右半内正、端点中点零，反射误差取反。 -/
theorem bias_cube_extrap_exact (n : ℕ) (hn : n≠0) (x : I) :
    biasExtrap n (biasPower 3) x-(x:ℝ)^3= -biasP x*(1-2*(x:ℝ))/(2*(n:ℝ)^2) := by
  rw [bias_extrap_eval,bias_cube_exact (2*n) (by omega),bias_cube_exact n hn]
  push_cast
  field_simp
  ring

theorem bias_cube_extrap_signs (n : ℕ) (hn : n≠0) (x : I) :
    ((0<(x:ℝ) ∧ (x:ℝ)<1/2) → biasExtrap n (biasPower 3) x-(x:ℝ)^3<0) ∧
    ((1/2<(x:ℝ) ∧ (x:ℝ)<1) → 0<biasExtrap n (biasPower 3) x-(x:ℝ)^3) ∧
    (biasExtrap n (biasPower 3) ⟨1-(x:ℝ),by constructor <;> linarith [x.2.1,x.2.2]⟩-(1-(x:ℝ))^3)=
      -(biasExtrap n (biasPower 3) x-(x:ℝ)^3) := by
  rw [bias_cube_extrap_exact n hn]
  have hp (h0 : 0<(x:ℝ)) (h1 : (x:ℝ)<1) : 0<biasP x := mul_pos h0 (sub_pos.mpr h1)
  have hN : 0<(n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  refine ⟨?_,?_,?_⟩
  · rintro ⟨h0,h1⟩
    apply div_neg_of_neg_of_pos _ (by positivity)
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos (hp h0 (by linarith))) (by linarith)
  · rintro ⟨h0,h1⟩
    apply div_pos _ (by positivity)
    exact mul_pos_of_neg_of_neg (neg_neg_of_pos (hp (by linarith) h1)) (by linarith)
  · rw [bias_cube_extrap_exact n hn]
    unfold biasP
    ring

theorem bias_quartic_derivative (x : I) :
    iteratedDerivWithin 2 (fun t:ℝ=>t^4) (Icc 0 1) x=12*(x:ℝ)^2 := by
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one) (by fun_prop) x.2,iteratedDeriv_pow]
  norm_num [Nat.descFactorial]

def biasQuarticLead : C(I,ℝ) := ⟨fun x=>6*(x:ℝ)^3*(1-(x:ℝ)),by fun_prop⟩

def biasThreeQuarters : I := ⟨3/4,by constructor <;> norm_num⟩

theorem bias_quartic_lead_max (x : I) :
    0≤biasQuarticLead x ∧ biasQuarticLead x≤81/128 ∧ biasQuarticLead biasThreeQuarters=81/128 := by
  change 0≤6*(x:ℝ)^3*(1-(x:ℝ)) ∧ 6*(x:ℝ)^3*(1-(x:ℝ))≤81/128 ∧ _
  refine ⟨mul_nonneg (by positivity [x.2.1]) (sub_nonneg.mpr x.2.2),?_,by norm_num [biasQuarticLead,biasThreeQuarters]⟩
  have h : (0:ℝ)≤6*((x:ℝ)-3/4)^2*((x:ℝ)^2+(x:ℝ)/2+3/16) := by positivity [x.2.1]
  nlinarith

/-- Math Workspace anchor: h-680d37b22a33cb23
四次函数 t⁴ 的 n·实际一致误差趋于81/128，首项 6x³(1−x) 在内点3/4达到最大。 -/
theorem bias_quartic_norm_limit :
    Tendsto (fun n:ℕ=>(n:ℝ)*‖bernsteinApproximation n (biasPower 4)-biasPower 4‖) atTop (𝓝 (81/128:ℝ)) := by
  have hC : ContDiffOn ℝ 2 (fun t:ℝ=>t^4) (Icc 0 1) := by fun_prop
  have he : biasF (fun t:ℝ=>t^4) hC.continuousOn=biasPower 4 := rfl
  have h := bias_voronovskaya (fun t:ℝ=>t^4) hC
  have hL : ∀ x : I, biasA1 (fun t:ℝ=>t^4) x=biasQuarticLead x := by
    intro x
    rw [biasA1,bias_quartic_derivative,biasP]
    change _=6*(x:ℝ)^3*(1-(x:ℝ))
    ring
  have ht : Tendsto (fun n:ℕ=>(n:ℝ) • (bernsteinApproximation n (biasPower 4)-biasPower 4)) atTop (𝓝 biasQuarticLead) := by
    apply Metric.tendsto_nhds.mpr
    intro e he'
    obtain ⟨N,hN⟩:=h (e/2) (by positivity)
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [dist_eq_norm]
    have hb : ‖(n:ℝ) • (bernsteinApproximation n (biasPower 4)-biasPower 4)-biasQuarticLead‖≤e/2 := by
      apply (ContinuousMap.norm_le_of_nonempty _).mpr
      intro x
      simp only [ContinuousMap.sub_apply,ContinuousMap.smul_apply,smul_eq_mul,Real.norm_eq_abs]
      have hx := hN n hn x
      rw [he,hL] at hx
      exact hx.le
    linarith
  have hn : ‖biasQuarticLead‖=81/128 := by
    apply le_antisymm
    · apply (ContinuousMap.norm_le_of_nonempty _).mpr
      intro x
      rw [Real.norm_eq_abs,abs_of_nonneg (bias_quartic_lead_max x).1]
      exact (bias_quartic_lead_max x).2.1
    · have hq := biasQuarticLead.norm_coe_le_norm biasThreeQuarters
      rw [Real.norm_eq_abs,(bias_quartic_lead_max biasThreeQuarters).2.2,abs_of_nonneg (by norm_num : 0≤(81/128:ℝ))] at hq
      exact hq
  simpa [norm_smul,Real.norm_eq_abs,Nat.abs_cast,hn] using ht.norm


def biasSmooth (m : ℕ) : C(I,ℝ) :=
  ⟨fun t=>(1-(t:ℝ))^m,by fun_prop⟩

theorem bias_smooth_shape (m : ℕ) :
    (∀ t∈Icc (0:ℝ) 1,0≤(1-t)^m) ∧ AntitoneOn (fun t:ℝ=>(1-t)^m) (Icc 0 1) ∧
      ConvexOn ℝ (Icc 0 1) (fun t:ℝ=>(1-t)^m) := by
  refine ⟨fun t ht=>pow_nonneg (sub_nonneg.mpr ht.2) _,?_,?_⟩
  · intro t ht u hu htu
    exact pow_le_pow_left₀ (sub_nonneg.mpr hu.2) (by linarith) _
  · refine ⟨convex_Icc _ _,?_⟩
    intro u hu v hv a b ha hb hab
    have h := (convexOn_pow m : ConvexOn ℝ (Ici 0) (fun x:ℝ=>x^m)).2
      (show 1-u∈Ici (0:ℝ) from sub_nonneg.mpr hu.2) (show 1-v∈Ici (0:ℝ) from sub_nonneg.mpr hv.2) ha hb hab
    simp only [smul_eq_mul] at h ⊢
    convert h using 2
    nlinarith

theorem bias_smooth_poly (m : ℕ) (x : I) :
    ( (1-X : ℝ[X])^m).eval (x:ℝ)=biasSmooth m x := by simp [biasSmooth]

theorem bias_smooth_operator_limit (n : ℕ) (hn : n≠0) (x : I) :
    Tendsto (fun m : ℕ=>bernsteinApproximation n (biasSmooth m) x) atTop (𝓝 ((1-(x:ℝ))^n)) := by
  have ht : Tendsto (fun m : ℕ=>∑ k : Fin n, bernstein n (k.succ:ℕ) x*(1-((bernstein.z k.succ:I):ℝ))^m) atTop (𝓝 (∑ _k : Fin n,(0:ℝ))) := by
    apply tendsto_finset_sum
    intro k _
    have h0 : 0≤1-((bernstein.z k.succ:I):ℝ) := sub_nonneg.mpr (bernstein.z k.succ).2.2
    have hk : 0<((bernstein.z k.succ:I):ℝ) := by
      change 0<((k.succ:ℕ):ℝ)/n
      exact div_pos (by exact_mod_cast (show 0<(k.succ:ℕ) by simp)) (by exact_mod_cast Nat.pos_of_ne_zero hn)
    have h1 : 1-((bernstein.z k.succ:I):ℝ)<1 := by linarith
    simpa only [mul_zero] using tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1)
  simp at ht
  have h := tendsto_const_nhds.add ht (f:=fun _ : ℕ=>(1-(x:ℝ))^n)
  simp only [add_zero] at h
  apply h.congr'
  filter_upwards [] with m
  rw [bernsteinApproximation.apply,Fin.sum_univ_succ]
  simp [biasSmooth,bernstein_apply,smul_eq_mul]

/-- Math Workspace anchor: h-a43bb10198ddefbb
固定任何 n≥1，存在 m≥2 及固定内点 x，非负、凸且单调不增的实多项式 (1−t)^m 满足 E_n f_m(x)<0。 -/
theorem bias_smooth_counterexample (n : ℕ) (hn : n≠0) :
    ∃ (m : ℕ) (x : I), 2≤m ∧ 0<(x:ℝ) ∧ (x:ℝ)<1 ∧
      (∀ t∈Icc (0:ℝ) 1,0≤(1-t)^m) ∧ AntitoneOn (fun t:ℝ=>(1-t)^m) (Icc 0 1) ∧
      ConvexOn ℝ (Icc 0 1) (fun t:ℝ=>(1-t)^m) ∧ biasExtrap n (biasSmooth m) x<0 := by
  obtain ⟨x,h0,h1,hq⟩:=bias_negative_point n hn
  have h2 : 2*n≠0 := by omega
  have ht := ((tendsto_const_nhds (x:=(2:ℝ))).mul (bias_smooth_operator_limit (2*n) h2 x)).sub (bias_smooth_operator_limit n hn x)
  rw [show 2*n=n*2 by omega,pow_mul,hq] at ht
  norm_num at ht
  have hneg : ∀ᶠ m : ℕ in atTop, biasExtrap n (biasSmooth m) x<0 := by
    have he := ht.eventually (eventually_lt_nhds (show -(1/8:ℝ)<(0:ℝ) by norm_num))
    simpa only [bias_extrap_eval,Nat.mul_comm n 2] using he
  obtain ⟨m,hm⟩:=(hneg.and (eventually_ge_atTop 2)).exists
  exact ⟨m,x,hm.2,h0,h1,(bias_smooth_shape m).1,(bias_smooth_shape m).2.1,(bias_smooth_shape m).2.2,hm.1⟩

theorem bias_square_sharp_full (n : ℕ) (hn : n≠0) :
    let f : ℝ→ℝ := fun t=>t^2
    let hf : ContDiffOn ℝ 2 f (Icc 0 1) := by fun_prop
    ‖shapeTarget 2 f (by simpa using hf)‖=2 ∧
      bernsteinApproximation n (biasF f hf.continuousOn) midpoint-f midpoint=
        ‖shapeTarget 2 f (by simpa using hf)‖*biasP midpoint/(2*(n:ℝ)) := by
  dsimp only
  let f : ℝ→ℝ := fun t=>t^2
  let hf : ContDiffOn ℝ 2 f (Icc 0 1) := by fun_prop
  let g := shapeTarget 2 f (by simpa using hf)
  have hg : g=ContinuousMap.const I 2 := by ext x; exact bias_square_derivative x
  have hnorm : ‖g‖=2 := by
    apply le_antisymm
    · apply (ContinuousMap.norm_le_of_nonempty _).mpr
      intro x
      rw [hg]
      norm_num
    · have h := g.norm_coe_le_norm midpoint
      rw [hg] at h ⊢
      simpa using h
  change ‖g‖=2 ∧ _
  refine ⟨hnorm,?_⟩
  change bernsteinApproximation n square_map midpoint-square_map midpoint=‖g‖*biasP midpoint/(2*(n:ℝ))
  rw [hnorm,(bias_convex_square_sharp n hn).2.2]
  norm_num [biasP,midpoint]
  ring

theorem bias_ramp_negative_on (n : ℕ) (hn : n≠0) (x : I) (h0 : 0<(1-(x:ℝ))^n) (h1 : (1-(x:ℝ))^n<1/2) :
    biasExtrap n (biasRampMap n) x<0 := by
  rw [bias_ramp_extrap n hn,show 2*n=n*2 by omega,pow_mul]
  nlinarith [mul_pos h0 (show 0<1-2*(1-(x:ℝ))^n by linarith)]

theorem bias_cube_zeroes (n : ℕ) (hn : n≠0) :
    biasExtrap n (biasPower 3) 0=0 ∧ biasExtrap n (biasPower 3) 1=1 ∧
    biasExtrap n (biasPower 3) midpoint=(1/2:ℝ)^3 := by
  have h := bias_extrap_endpoints n hn (biasPower 3)
  refine ⟨by simpa [biasPower] using h.1,by simpa [biasPower] using h.2,?_⟩
  have hh:=bias_cube_extrap_exact n hn midpoint
  norm_num [biasP,midpoint] at hh ⊢
  linarith

theorem bias_sixth_absolute_bound (n : ℕ) (hn : n≠0) (x : I) :
    |biasMoment n 6 x|≤161/(n:ℝ)^3 := by
  have h : 0≤biasMoment n 6 x := by
    unfold biasMoment
    exact Finset.sum_nonneg fun k _=>mul_nonneg ((show Even 6 by decide).pow_nonneg _) bernstein_nonneg
  rw [abs_of_nonneg h]
  exact (bias_moment_even_bounds n hn x).2.2

theorem bias_smooth_fixed_limit (n : ℕ) (hn : n≠0) (x : I) (hx : (1-(x:ℝ))^n=1/4) :
    Tendsto (fun m : ℕ=>biasExtrap n (biasSmooth m) x) atTop (𝓝 (-1/8:ℝ)) := by
  have h2 : 2*n≠0 := by omega
  have ht := ((tendsto_const_nhds (x:=(2:ℝ))).mul (bias_smooth_operator_limit (2*n) h2 x)).sub (bias_smooth_operator_limit n hn x)
  have hq : (1-(x:ℝ))^(2*n)=((1-(x:ℝ))^n)^2 := by
    rw [show 2*n=n*2 by omega,pow_mul]
  rw [hq,hx] at ht
  norm_num at ht ⊢
  exact ht

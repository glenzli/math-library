import MathLibrary.ApproximationTheory.BernsteinBounds
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Choose
import Mathlib.Topology.UniformSpace.HeineCantor

namespace MathLibrary.ApproximationTheory
open Set Filter Polynomial
open scoped BigOperators unitInterval Topology Polynomial
noncomputable section

def shapePoly (n : ℕ) (a : ℕ→ℝ) : ℝ[X] :=
  ∑ k∈Finset.range (n+1), C (a k)*bernsteinPolynomial ℝ n k

def shapeData (n : ℕ) (f : ℝ→ℝ) (k : ℕ) : ℝ := f ((k:ℝ)/n)

def shapeApprox (n : ℕ) (f : ℝ→ℝ) (x : ℝ) : ℝ := (shapePoly n (shapeData n f)).eval x

def shapeDelta (a : ℕ→ℝ) (k : ℕ) : ℝ := a (k+1)-a k

def shapeDiff (r : ℕ) (a : ℕ→ℝ) : ℕ→ℝ := (shapeDelta^[r]) a

theorem shape_poly_eval (n : ℕ) (a : ℕ→ℝ) (x : I) :
    (shapePoly n a).eval (x:ℝ)=∑ k∈Finset.range (n+1),a k*bernstein n k x := by
  simp [shapePoly,Polynomial.eval_finset_sum,bernstein,Polynomial.toContinuousMapOn,Polynomial.toContinuousMap]

theorem shape_approx_continuousMap (n : ℕ) (f : ℝ→ℝ) (hf : ContinuousOn f (Icc 0 1)) (x : I) :
    shapeApprox n f x=bernsteinApproximation n (⟨fun x : I=>f x,hf.restrict⟩ : C(I,ℝ)) x := by
  rw [shapeApprox,shape_poly_eval,bernsteinApproximation.apply,Finset.sum_range]
  simp [shapeData,bernstein.z,mul_comm]

theorem shape_bernstein_probability (n : ℕ) (x : I) : ∑ k∈Finset.range (n+1),bernstein n k x=1 := by
  rw [Finset.sum_range]
  exact bernstein.probability n x

theorem shape_poly_derivative (n : ℕ) (a : ℕ→ℝ) :
    derivative (shapePoly (n+1) a)=C ((n:ℝ)+1)*shapePoly n (shapeDelta a) := by
  unfold shapePoly
  rw [derivative_sum,Finset.sum_range_succ']
  simp only [derivative_C_mul,bernsteinPolynomial.derivative_succ_aux,bernsteinPolynomial.derivative_zero,
    Nat.add_sub_cancel,shapeDelta]
  let N : ℝ[X] := C ((n:ℝ)+1)
  have hN : N=(n:ℝ[X])+1 := by simp [N]
  have hs : (∑ k∈Finset.range (n+1),C (a (k+1))*bernsteinPolynomial ℝ n (k+1))+
      C (a 0)*bernsteinPolynomial ℝ n 0 =
      ∑ k∈Finset.range (n+1), C (a k)*bernsteinPolynomial ℝ n k := by
    rw [← Finset.sum_range_succ' (fun k=>C (a k)*bernsteinPolynomial ℝ n k) (n+1),
      Finset.sum_range_succ,bernsteinPolynomial.eq_zero_of_lt ℝ (by omega)]
    simp
  have hL : (∑ k∈Finset.range (n+1),C (a (k+1))*((↑n+1)*(bernsteinPolynomial ℝ n k-bernsteinPolynomial ℝ n (k+1)))) =
      N*((∑ k∈Finset.range (n+1),C (a (k+1))*bernsteinPolynomial ℝ n k)-
         ∑ k∈Finset.range (n+1),C (a (k+1))*bernsteinPolynomial ℝ n (k+1)) := by
    rw [mul_sub,Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [hN]
    ring
  rw [hL,Nat.cast_succ,← hN]
  change N*((∑ k∈Finset.range (n+1),C (a (k+1))*bernsteinPolynomial ℝ n k)-
     ∑ k∈Finset.range (n+1),C (a (k+1))*bernsteinPolynomial ℝ n (k+1))+
     C (a 0)*(-N*bernsteinPolynomial ℝ n 0) =
     N*∑ k∈Finset.range (n+1),C (a (k+1)-a k)*bernsteinPolynomial ℝ n k
  simp only [map_sub,sub_mul,Finset.sum_sub_distrib,← hs]
  ring

theorem shape_poly_scalar_deriv (r : ℕ) (c : ℝ) (p : ℝ[X]) :
    ((derivative : ℝ[X]→ℝ[X])^[r]) (C c*p)=C c*((derivative : ℝ[X]→ℝ[X])^[r]) p := by
  induction r with
  | zero => rfl
  | succ r ih => rw [Function.iterate_succ_apply',ih,derivative_C_mul,Function.iterate_succ_apply']

theorem shape_poly_iterated (n r : ℕ) (hr : r≤n) (a : ℕ→ℝ) :
    ((derivative : ℝ[X]→ℝ[X])^[r]) (shapePoly n a)=
      C (n.descFactorial r : ℝ)*shapePoly (n-r) (shapeDiff r a) := by
  induction r with
  | zero => simp [shapeDiff]
  | succ r ih =>
    have hn : 0<n-r := by omega
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [Function.iterate_succ_apply',ih (by omega),derivative_C_mul,hk,shape_poly_derivative]
    rw [Nat.descFactorial_succ, Nat.cast_mul,hk, Nat.cast_succ,map_mul]
    rw [show n-(r+1)=k by omega]
    have he : shapeDiff (r+1) a=shapeDelta (shapeDiff r a) := Function.iterate_succ_apply' _ _ _
    rw [he]
    ring

theorem shape_analytic_iterated (p : ℝ[X]) (r : ℕ) :
    iteratedDeriv r (fun x : ℝ=>p.eval x)=fun x=>(((derivative : ℝ[X]→ℝ[X])^[r]) p).eval x := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [iteratedDeriv_succ,ih,Function.iterate_succ_apply']
    funext x
    exact (((derivative : ℝ[X]→ℝ[X])^[r]) p).deriv

/-- Math Workspace anchor: h-1a69a925d0f8de9d
任意真实有限 Bernstein 读数 a_k 形成的多项式，其每阶 0≤r≤n 的真实解析导数精确等于 n 的下降乘积乘次数 n−r 的 Bernstein 加权第 r 阶前向差；在两端同样成立。 -/
theorem shape_analytic_derivative_formula (n r : ℕ) (hr : r≤n) (a : ℕ→ℝ) (x : I) :
    iteratedDeriv r (fun t : ℝ=>(shapePoly n a).eval t) x=
      (n.descFactorial r : ℝ)*∑ k∈Finset.range (n-r+1),shapeDiff r a k*bernstein (n-r) k x := by
  rw [shape_analytic_iterated,shape_poly_iterated n r hr]
  simp only [Polynomial.eval_mul,Polynomial.eval_C,shape_poly_eval]

theorem shape_diff_one (a : ℕ→ℝ) (k : ℕ) : shapeDiff 1 a k=a (k+1)-a k := rfl

theorem shape_diff_two (a : ℕ→ℝ) (k : ℕ) :
    shapeDiff 2 a k=a (k+2)-2*a (k+1)+a k := by
  unfold shapeDiff
  simp only [Function.iterate_succ_apply',Function.iterate_zero_apply,shapeDelta]
  ring

theorem shape_deriv_nonnegative (n r : ℕ) (hr : r≤n) (a : ℕ→ℝ)
    (ha : ∀ k≤n-r,0≤shapeDiff r a k) (x : I) :
    0 ≤ iteratedDeriv r (fun t : ℝ=>(shapePoly n a).eval t) x := by
  rw [shape_analytic_derivative_formula n r hr]
  apply mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg ?_)
  intro k hk
  exact mul_nonneg (ha k (by have h := Finset.mem_range.mp hk; omega)) bernstein_nonneg

theorem shape_deriv_nonpositive (n r : ℕ) (hr : r≤n) (a : ℕ→ℝ)
    (ha : ∀ k≤n-r,shapeDiff r a k≤0) (x : I) :
    iteratedDeriv r (fun t : ℝ=>(shapePoly n a).eval t) x≤0 := by
  rw [shape_analytic_derivative_formula n r hr]
  apply mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (Finset.sum_nonpos ?_)
  intro k hk
  exact mul_nonpos_of_nonpos_of_nonneg (ha k (by have h := Finset.mem_range.mp hk; omega)) bernstein_nonneg

theorem shape_monotone (n : ℕ) (hn : 1≤n) (a : ℕ→ℝ)
    (h : ∀ k<n,a k≤a (k+1)) : MonotoneOn (fun x : ℝ=>(shapePoly n a).eval x) (Icc 0 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) (shapePoly n a).continuous.continuousOn
    (shapePoly n a).differentiable.differentiableOn
  intro x hx
  have hx' : x∈Icc (0:ℝ) 1 := interior_subset hx
  have hh := shape_deriv_nonnegative n 1 hn a (fun k hk=>by rw [shape_diff_one]; exact sub_nonneg.mpr (h k (by omega))) ⟨x,hx'⟩
  simpa only [iteratedDeriv_one] using hh

/-- Math Workspace anchor: h-81d4bec5e8ad239b
任意合法次数，对有限读数相邻差非负曲线不减，第二差非负曲线凸；原函数凸时等距网格中心凸性蕴涵此条件；固定 r 阶差统一同号则真实 r 阶导数同号。 -/
theorem shape_convex (n : ℕ) (hn : 2≤n) (a : ℕ→ℝ)
    (h : ∀ k≤n-2,0≤a (k+2)-2*a (k+1)+a k) :
    ConvexOn ℝ (Icc 0 1) (fun x : ℝ=>(shapePoly n a).eval x) := by
  apply convexOn_of_deriv2_nonneg (convex_Icc _ _) (shapePoly n a).continuous.continuousOn
    (shapePoly n a).differentiable.differentiableOn
  · have he : deriv (fun x : ℝ=>(shapePoly n a).eval x)=fun x=>((shapePoly n a).derivative).eval x :=
      funext (fun x=>(shapePoly n a).deriv)
    rw [he]
    exact (shapePoly n a).derivative.differentiable.differentiableOn
  · intro x hx
    have hx' : x∈Icc (0:ℝ) 1 := interior_subset hx
    have hh := shape_deriv_nonnegative n 2 hn a (fun k hk=>by rw [shape_diff_two]; exact h k hk) ⟨x,hx'⟩
    simpa [iteratedDeriv_succ,iteratedDeriv_one,Function.iterate_succ_apply'] using hh

theorem shape_convex_data (n : ℕ) (hn : 2≤n) (f : ℝ→ℝ) (hf : ConvexOn ℝ (Icc 0 1) f) :
    ConvexOn ℝ (Icc 0 1) (shapeApprox n f) := by
  apply shape_convex n hn
  intro k hk
  have hp : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hA : (k:ℝ)/n∈Icc (0:ℝ) 1 := ⟨by positivity, (div_le_one hp).mpr (by exact_mod_cast (show k≤n by omega))⟩
  have hB : ((k:ℝ)+2)/n∈Icc (0:ℝ) 1 := ⟨by positivity,(div_le_one hp).mpr (by exact_mod_cast (show k+2≤n by omega))⟩
  have hh := hf.2 hA hB (by norm_num : (0:ℝ)≤1/2) (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1/2:ℝ)+1/2=1)
  rw [smul_eq_mul,smul_eq_mul,show (1/2:ℝ)*((k:ℝ)/n)+1/2*(((k:ℝ)+2)/n)=((k:ℝ)+1)/n by ring] at hh
  simp only [shapeData,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one]
  simp only [smul_eq_mul] at hh
  linarith

theorem shape_diff_bound (r : ℕ) (a : ℕ→ℝ) (M : ℝ) (h : ∀ k,|a k|≤M) (k : ℕ) :
    |shapeDiff r a k|≤2^r*M := by
  induction r generalizing k with
  | zero => simpa [shapeDiff] using h k
  | succ r ih =>
    simp only [shapeDiff,Function.iterate_succ_apply',shapeDelta] at *
    have he := (abs_sub _ _).trans (add_le_add (ih (k+1)) (ih k))
    rw [pow_succ]
    linarith

theorem shape_data_diff_poly_sub (n : ℕ) (a b : ℕ→ℝ) :
    shapePoly n (a-b)=shapePoly n a-shapePoly n b := by
  unfold shapePoly
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  simp [sub_mul]

theorem shape_diff_sub (r : ℕ) (a b : ℕ→ℝ) : shapeDiff r (a-b)=shapeDiff r a-shapeDiff r b := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [shapeDiff,Function.iterate_succ_apply'] at *
    rw [ih]
    funext k
    simp [shapeDelta]; ring

theorem shape_derivative_noise (n r : ℕ) (hr : r≤n) (a : ℕ→ℝ) (M : ℝ) (hm : ∀ k,|a k|≤M) (x : I) :
    |iteratedDeriv r (fun t : ℝ=>(shapePoly n a).eval t) x|≤(n.descFactorial r:ℝ)*2^r*M := by
  rw [shape_analytic_derivative_formula n r hr,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  have h : |∑ k∈Finset.range (n-r+1),shapeDiff r a k*bernstein (n-r) k x|≤2^r*M := by
    calc
      _ ≤ ∑ k∈Finset.range (n-r+1),|shapeDiff r a k*bernstein (n-r) k x| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k∈Finset.range (n-r+1),2^r*M*bernstein (n-r) k x := by
        apply Finset.sum_le_sum
        intro k _
        rw [abs_mul,abs_of_nonneg bernstein_nonneg]
        exact mul_le_mul_of_nonneg_right (shape_diff_bound r a M hm k) bernstein_nonneg
      _ = _ := by rw [← Finset.mul_sum,shape_bernstein_probability,mul_one]
  calc
    _ ≤ (n.descFactorial r:ℝ)*(2^r*M) := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
    _ = _ := by ring

def shapeForward (r : ℕ) (h : ℝ) (g : ℝ→ℝ) (x : ℝ) : ℝ :=
  match r with
  | 0 => g x
  | i+1 => shapeForward i h g (x+h)-shapeForward i h g x

theorem shape_diff_forward (r : ℕ) (h : ℝ) (g : ℝ→ℝ) (x : ℝ) (k : ℕ) :
    shapeDiff r (fun j=>g (x+(j:ℝ)*h)) k=shapeForward r h g (x+(k:ℝ)*h) := by
  induction r generalizing k with
  | zero => rfl
  | succ r ih =>
    simp only [shapeDiff,Function.iterate_succ_apply',shapeDelta] at *
    rw [ih (k+1),ih k,shapeForward]
    push_cast
    rw [show x+((k:ℝ)+1)*h=x+(k:ℝ)*h+h by ring]

def ShapeChain (r : ℕ) (F : ℕ→ℝ→ℝ) : Prop :=
  (∀ i≤r,ContinuousOn (F i) (Icc 0 1)) ∧
  ∀ i<r,∀ x∈Ioo (0:ℝ) 1,HasDerivAt (F i) (F (i+1) x) x

theorem shape_forward_continuous (r : ℕ) (h : ℝ) (hh : 0≤h) (g : ℝ→ℝ)
    (hg : ContinuousOn g (Icc 0 1)) :
    ContinuousOn (shapeForward r h g) (Icc 0 (1-(r:ℝ)*h)) := by
  induction r with
  | zero => simpa [shapeForward] using hg
  | succ r ih =>
    change ContinuousOn (fun x=>shapeForward r h g (x+h)-shapeForward r h g x) _
    apply ContinuousOn.sub
    · apply ih.comp (continuous_id.add continuous_const).continuousOn
      intro x hx
      change x+h∈Icc (0:ℝ) (1-(r:ℝ)*h)
      refine ⟨by linarith [hx.1],?_⟩
      push_cast at hx
      linarith [hx.2]
    · apply ih.mono
      intro x hx
      refine ⟨hx.1,?_⟩
      push_cast at hx
      linarith [hx.2]

theorem shape_forward_hasDeriv (r : ℕ) (h : ℝ) (hh : 0≤h) (f g : ℝ→ℝ)
    (hg : ∀ x∈Ioo (0:ℝ) 1,HasDerivAt f (g x) x) (x : ℝ)
    (ha : 0<x) (hb : x+(r:ℝ)*h<1) :
    HasDerivAt (shapeForward r h f) (shapeForward r h g x) x := by
  induction r generalizing x with
  | zero => exact hg x ⟨ha,by simpa using hb⟩
  | succ r ih =>
    have h1 : x+h+(r:ℝ)*h<1 := by push_cast at hb; linarith
    have h2 : x+(r:ℝ)*h<1 := by push_cast at hb; linarith
    have hleft := (ih (x+h) (by linarith) h1).comp x ((hasDerivAt_id x).add_const h)
    have hright := ih x ha h2
    simpa [shapeForward,Function.comp_def] using hleft.sub hright

theorem shape_forward_MVT (r : ℕ) (h : ℝ) (hh : 0<h) (F : ℕ→ℝ→ℝ) (hf : ShapeChain r F)
    (x : ℝ) (ha : 0≤x) (hb : x+(r:ℝ)*h≤1) :
    ∃ z∈Icc x (x+(r:ℝ)*h), shapeForward r h (F 0) x=h^r*F r z := by
  induction r generalizing F x with
  | zero => exact ⟨x,by simp,by simp [shapeForward]⟩
  | succ r ih =>
    let g := shapeForward r h (F 0)
    have hc : ContinuousOn g (Icc x (x+h)) := by
      apply (shape_forward_continuous r h hh.le (F 0) (hf.1 0 (by omega))).mono
      intro z hz
      refine ⟨ha.trans hz.1,?_⟩
      push_cast at hb
      linarith [hz.2]
    have hder (z : ℝ) (hz : z∈Ioo x (x+h)) :
        HasDerivAt g (shapeForward r h (F 1) z) z := by
      apply shape_forward_hasDeriv r h hh.le (F 0) (F 1) (hf.2 0 (by omega)) z (by linarith [hz.1])
      push_cast at hb
      linarith [hz.2]
    obtain ⟨z,hz,he⟩ := exists_deriv_eq_slope g (show x<x+h by linarith) hc
      (fun z hz=>(hder z hz).differentiableAt.differentiableWithinAt)
    rw [(hder z hz).deriv,add_sub_cancel_left] at he
    let G : ℕ→ℝ→ℝ := fun i=>F (i+1)
    have hG : ShapeChain r G := ⟨fun i hi=>hf.1 (i+1) (by omega),fun i hi=>hf.2 (i+1) (by omega)⟩
    have hz1 : 0≤z := by linarith [hz.1]
    have hz2 : z+(r:ℝ)*h≤1 := by push_cast at hb; linarith [hz.2]
    obtain ⟨w,hw,hwv⟩ := ih G hG z hz1 hz2
    change shapeForward r h (F 1) z=h^r*F (r+1) w at hwv
    rw [hwv] at he
    refine ⟨w,⟨by linarith [hw.1,hz.1],by push_cast; linarith [hw.2,hz.2]⟩,?_⟩
    change g (x+h)-g x=h^(r+1)*F (r+1) w
    rw [pow_succ]
    have hEq := (eq_div_iff hh.ne').mp he
    linarith [show h^r*h*F (r+1) w=(h^r*F (r+1) w)*h by ring]

theorem shape_chain_of_contDiff (r : ℕ) (f : ℝ→ℝ) (hf : ContDiffOn ℝ (r:ℕ) f (Icc 0 1)) :
    ShapeChain r (fun i=>iteratedDerivWithin i f (Icc 0 1)) := by
  have hs := uniqueDiffOn_Icc (by norm_num : (0:ℝ)<1)
  refine ⟨fun i hi=>hf.continuousOn_iteratedDerivWithin (by exact_mod_cast hi) hs,?_⟩
  intro i hi x hx
  have hd := hf.differentiableOn_iteratedDerivWithin (by exact_mod_cast hi) hs x ⟨hx.1.le,hx.2.le⟩
  change HasDerivAt (iteratedDerivWithin i f (Icc 0 1)) (iteratedDerivWithin (i+1) f (Icc 0 1) x) x
  rw [iteratedDerivWithin_succ]
  exact hd.hasDerivWithinAt.hasDerivAt (Icc_mem_nhds hx.1 hx.2)

theorem shape_grid_diff_MVT (n r k : ℕ) (hn : 0<n) (hk : k+r≤n) (f : ℝ→ℝ)
    (hf : ContDiffOn ℝ (r:ℕ) f (Icc 0 1)) :
    ∃ z∈Icc ((k:ℝ)/n) (((k:ℝ)+r)/n),
      (n:ℝ)^r*shapeDiff r (shapeData n f) k=iteratedDerivWithin r f (Icc 0 1) z := by
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  let F : ℕ→ℝ→ℝ := fun i=>iteratedDerivWithin i f (Icc 0 1)
  have hF := shape_chain_of_contDiff r f hf
  have hbase : (k:ℝ)/n+(r:ℝ)*(1/(n:ℝ))≤1 := by
    rw [show (k:ℝ)/n+(r:ℝ)*(1/(n:ℝ))=((k:ℝ)+r)/n by ring]
    apply (div_le_one hn').mpr
    exact_mod_cast hk
  obtain ⟨z,hz,he⟩ := shape_forward_MVT r (1/(n:ℝ)) (by positivity) F hF ((k:ℝ)/n) (by positivity) hbase
  have hdata : shapeData n f=(fun j : ℕ=>f (0+(j:ℝ)*(1/(n:ℝ)))) := by funext j; simp [shapeData,div_eq_mul_inv]
  refine ⟨z,?_,?_⟩
  · rw [show (k:ℝ)/n+(r:ℝ)*(1/(n:ℝ))=((k:ℝ)+r)/n by ring] at hz
    exact hz
  · rw [hdata,shape_diff_forward,zero_add]
    have he' : shapeForward r (1/(n:ℝ)) f ((k:ℝ)/n)= (1/(n:ℝ))^r*F r z := by simpa [F] using he
    rw [show (k:ℝ)*(1/(n:ℝ))=(k:ℝ)/n by simp [div_eq_mul_inv],he',← mul_assoc,← mul_pow]
    simp [hn'.ne',F]

def shapeNormalized (n r : ℕ) (f : ℝ→ℝ) : C(I,ℝ) :=
  (shapePoly (n-r) (fun k=>(n:ℝ)^r*shapeDiff r (shapeData n f) k)).toContinuousMapOn I

def shapeTarget (r : ℕ) (f : ℝ→ℝ) (hf : ContDiffOn ℝ (r:ℕ) f (Icc 0 1)) : C(I,ℝ) :=
  ⟨fun x : I=>iteratedDerivWithin r f (Icc 0 1) x,
    (hf.continuousOn_iteratedDerivWithin (le_refl _) (uniqueDiffOn_Icc (by norm_num))).restrict⟩

theorem shape_grid_distance (n r k : ℕ) (hn : r<n) (hk : k≤n-r) (z : ℝ)
    (hz : z∈Icc ((k:ℝ)/n) (((k:ℝ)+r)/n)) :
    |z-(k:ℝ)/(n-r:ℕ)|≤(r:ℝ)/n := by
  have hn' : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hm' : (0:ℝ)<(n-r:ℕ) := by exact_mod_cast (show 0<n-r by omega)
  have hk' : (k:ℝ)≤(n-r:ℕ) := by exact_mod_cast hk
  have hnmr : ((n-r:ℕ):ℝ)=(n:ℝ)-r := by exact_mod_cast (Nat.cast_sub (by omega : r≤n) : ((n-r:ℕ):ℝ)=(n:ℝ)-r)
  have h1 : (k:ℝ)/n≤(k:ℝ)/(n-r:ℕ) := by
    exact div_le_div_of_nonneg_left (by positivity) hm' (by exact_mod_cast Nat.sub_le n r)
  have h2 : (k:ℝ)/(n-r:ℕ)≤((k:ℝ)+r)/n := by
    apply (div_le_div_iff₀ hm' hn').mpr
    rw [hnmr] at hk' ⊢
    nlinarith [mul_nonneg (Nat.cast_nonneg r : (0:ℝ)≤r) (show 0≤(n:ℝ)-(r:ℝ)-(k:ℝ) by linarith)]
  apply abs_le.mpr
  constructor <;> linarith [hz.1,hz.2,show (k:ℝ)/n+(r:ℝ)/n=((k:ℝ)+r)/n by ring]

theorem shape_normalized_close (n r : ℕ) (hn : r<n) (f : ℝ→ℝ)
    (hf : ContDiffOn ℝ (r:ℕ) f (Icc 0 1)) (δ ε : ℝ) (_hδ : 0<δ)
    (hmod : ∀ a b : I, dist a b<δ→dist (shapeTarget r f hf a) (shapeTarget r f hf b)<ε)
    (hrn : (r:ℝ)/n<δ) :
    ‖shapeNormalized n r f-bernsteinApproximation (n-r) (shapeTarget r f hf)‖≤ε := by
  apply (ContinuousMap.norm_le_of_nonempty _).mpr
  intro x
  rw [ContinuousMap.sub_apply,Real.norm_eq_abs]
  change |(shapePoly (n-r) _).eval (x:ℝ)-bernsteinApproximation (n-r) (shapeTarget r f hf) x|≤ε
  rw [shape_poly_eval,bernsteinApproximation.apply,Finset.sum_range]
  simp only [smul_eq_mul]
  have he : (∑ k : Fin (n-r+1), (n:ℝ)^r*shapeDiff r (shapeData n f) k*bernstein (n-r) k x)-
    ∑ k : Fin (n-r+1),bernstein (n-r) k x*shapeTarget r f hf (bernstein.z k)=
      ∑ k : Fin (n-r+1),((n:ℝ)^r*shapeDiff r (shapeData n f) k-shapeTarget r f hf (bernstein.z k))*bernstein (n-r) k x := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [he]
  calc
    _ ≤ ∑ k : Fin (n-r+1),|((n:ℝ)^r*shapeDiff r (shapeData n f) k-shapeTarget r f hf (bernstein.z k))*bernstein (n-r) k x| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k : Fin (n-r+1), ε*bernstein (n-r) k x := by
      apply Finset.sum_le_sum
      intro k _
      rw [abs_mul,abs_of_nonneg bernstein_nonneg]
      apply mul_le_mul_of_nonneg_right _ bernstein_nonneg
      have hk : (k:ℕ)+r≤n := by have h:=k.is_le; omega
      obtain ⟨z,hz,heq⟩ := shape_grid_diff_MVT n r k (by omega) hk f hf
      have hzI : z∈Icc (0:ℝ) 1 := by
        refine ⟨(by positivity : (0:ℝ)≤(k:ℝ)/n).trans hz.1,hz.2.trans ?_⟩
        exact (div_le_one (by exact_mod_cast (show 0<n by omega))).mpr (by exact_mod_cast hk)
      let zz : I := ⟨z,hzI⟩
      have hdist : dist zz (bernstein.z k)≤(r:ℝ)/n := by
        change dist z ((k:ℝ)/(n-r:ℕ))≤_
        rw [Real.dist_eq]
        exact shape_grid_distance n r k hn k.is_le _ hz
      have hd := hmod zz (bernstein.z k) (hdist.trans_lt hrn)
      rw [Real.dist_eq] at hd
      rw [heq]
      exact hd.le
    _ = ε := by rw [← Finset.mul_sum,bernstein.probability,mul_one]

theorem shape_normalized_tendsto (r : ℕ) (f : ℝ→ℝ)
    (hf : ContDiffOn ℝ (r:ℕ) f (Icc 0 1)) :
    Tendsto (fun n=>shapeNormalized n r f) atTop (𝓝 (shapeTarget r f hf)) := by
  let g := shapeTarget r f hf
  have hB : Tendsto (fun n=>bernsteinApproximation (n-r) g) atTop (𝓝 g) :=
    (bernsteinApproximation_uniform g).comp (Filter.tendsto_sub_atTop_nat r)
  have hu := Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous g.continuous)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ,hδ,hmod⟩ := hu (ε/3) (by positivity)
  obtain ⟨N,hN⟩ := exists_nat_gt ((r:ℝ)/δ)
  have hlarge : ∀ᶠ n : ℕ in atTop, r<n ∧ (r:ℝ)/n<δ := eventually_atTop.mpr
    ⟨max (r+1) N,fun n hn=>by
      have hr : r<n := lt_of_lt_of_le (by omega) ((le_max_left _ _).trans hn)
      refine ⟨hr,(div_lt_iff₀ (by exact_mod_cast (show 0<n by omega))).mpr ?_⟩
      have he := (div_lt_iff₀ hδ).mp hN
      have hn' : (N:ℝ)≤n := by exact_mod_cast (le_max_right _ _).trans hn
      exact he.trans_le (mul_le_mul_of_nonneg_right hn' hδ.le) |>.trans_eq (mul_comm _ _)⟩
  filter_upwards [hlarge,Metric.tendsto_nhds.mp hB (ε/3) (by positivity)] with n hn hBn
  have h1 := shape_normalized_close n r hn.1 f hf δ (ε/3) hδ hmod hn.2
  rw [dist_eq_norm] at hBn ⊢
  change ‖shapeNormalized n r f-g‖<ε
  have h2 : ‖shapeNormalized n r f-g‖≤‖shapeNormalized n r f-bernsteinApproximation (n-r) g‖+
      ‖bernsteinApproximation (n-r) g-g‖ := by
    simpa only [sub_add_sub_cancel] using norm_add_le (shapeNormalized n r f-bernsteinApproximation (n-r) g)
      (bernsteinApproximation (n-r) g-g)
  change ‖shapeNormalized n r f-bernsteinApproximation (n-r) g‖≤ε/3 at h1
  linarith

def shapeDerivMap (n r : ℕ) (f : ℝ→ℝ) : C(I,ℝ) :=
  (((derivative : ℝ[X]→ℝ[X])^[r]) (shapePoly n (shapeData n f))).toContinuousMapOn I

theorem shape_derivative_map_eval (n r : ℕ) (f : ℝ→ℝ) (x : I) :
    shapeDerivMap n r f x=iteratedDeriv r (shapeApprox n f) (x:ℝ) := by
  unfold shapeApprox
  rw [shape_analytic_iterated]
  rfl

theorem shape_derivative_scale (n r : ℕ) (hn : r≤n) (hN : 0<n) (f : ℝ→ℝ) :
    shapeDerivMap n r f=((n.descFactorial r:ℝ)/(n:ℝ)^r)•shapeNormalized n r f := by
  ext x
  rw [ContinuousMap.smul_apply,smul_eq_mul,shape_derivative_map_eval]
  unfold shapeApprox
  rw [shape_analytic_derivative_formula n r hn]
  change _=((n.descFactorial r:ℝ)/(n:ℝ)^r)*(shapePoly (n-r) _).eval (x:ℝ)
  rw [shape_poly_eval]
  rw [Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  have hnn : (n:ℝ)≠0 := by exact_mod_cast hN.ne'
  field_simp [hnn]

theorem shape_desc_factor_tendsto (r : ℕ) :
    Tendsto (fun n : ℕ=>(n.descFactorial r:ℝ)/(n:ℝ)^r) atTop (𝓝 1) := by
  have hn : ∀ᶠ n : ℕ in atTop, (n:ℝ)^r≠0 := eventually_atTop.mpr
    ⟨1,fun n hn=>pow_ne_zero _ (by exact_mod_cast (show n≠0 by omega))⟩
  exact (Asymptotics.isEquivalent_iff_tendsto_one hn).mp (isEquivalent_descFactorial r)

/-- Math Workspace anchor: h-1fac8dc7de16c001
固定任意阶 r，若真实 f 在闭区间满足 ContDiffOn ℝ r（端点按区间单侧导数），其真 Bernstein 多项式解析 r 阶导数在 C([0,1],ℝ) 一致收敛到 iteratedDerivWithin r f；对 m≥r 的全部 0 至 m 阶结论成立。 -/
theorem shape_simultaneous_derivatives (r : ℕ) (f : ℝ→ℝ)
    (hf : ContDiffOn ℝ (r:ℕ) f (Icc 0 1)) :
    Tendsto (fun n=>shapeDerivMap n r f) atTop (𝓝 (shapeTarget r f hf)) := by
  have h := (shape_desc_factor_tendsto r).smul (shape_normalized_tendsto r f hf)
  rw [one_smul] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (r+1)] with n hn
  exact (shape_derivative_scale n r (by omega) (by omega) f).symm

theorem shape_basis_elevate (n k : ℕ) (hk : k≤n) (x : I) :
    bernstein n k x=((n:ℝ)+1-k)/((n:ℝ)+1)*bernstein (n+1) k x+
      ((k:ℝ)+1)/((n:ℝ)+1)*bernstein (n+1) (k+1) x := by
  simp only [bernstein_apply]
  have h1 : ((n:ℝ)+1-(k:ℝ))*((n+1).choose k:ℝ)=((n:ℝ)+1)*(n.choose k:ℝ) := by
    have he := congrArg (fun a : ℕ=>(a:ℝ)) ((Nat.choose_mul_succ_eq n k).symm)
    push_cast [Nat.cast_sub (by omega : k≤n+1)] at he
    linarith
  have h2 : ((k:ℝ)+1)*((n+1).choose (k+1):ℝ)=((n:ℝ)+1)*(n.choose k:ℝ) := by
    have he := congrArg (fun a : ℕ=>(a:ℝ)) ((Nat.add_one_mul_choose_eq n k).symm)
    push_cast at he
    linarith
  rw [show n+1-k=(n-k)+1 by omega,show n+1-(k+1)=n-k by omega,pow_succ (1-(x:ℝ)),pow_succ (x:ℝ)]
  have hs : (n:ℝ)+1≠0 := by positivity
  field_simp [hs]
  linear_combination -((x:ℝ)^k*(1-(x:ℝ))^(n-k)*(1-(x:ℝ)))*h1-
    ((x:ℝ)^k*(1-(x:ℝ))^(n-k)*(x:ℝ))*h2

def shapeElevated (n : ℕ) (a : ℕ→ℝ) (k : ℕ) : ℝ :=
  (((n:ℝ)+1-k)/((n:ℝ)+1))*a k+((k:ℝ)/((n:ℝ)+1))*a (k-1)

theorem shape_elevation (n : ℕ) (a : ℕ→ℝ) (x : I) :
    (shapePoly n a).eval (x:ℝ)=(shapePoly (n+1) (shapeElevated n a)).eval (x:ℝ) := by
  rw [shape_poly_eval,shape_poly_eval]
  have he : (∑ k∈Finset.range (n+1),a k*bernstein n k x)=
      ∑ k∈Finset.range (n+1),a k*(((n:ℝ)+1-k)/((n:ℝ)+1)*bernstein (n+1) k x+
        ((k:ℝ)+1)/((n:ℝ)+1)*bernstein (n+1) (k+1) x) := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [shape_basis_elevate n k (by have h:=Finset.mem_range.mp hk; omega)]
  rw [he]
  simp only [shapeElevated,add_mul,mul_add,Finset.sum_add_distrib]
  rw [Finset.sum_range_succ (fun k=>(((n:ℝ)+1-k)/((n:ℝ)+1)*a k)*bernstein (n+1) k x) (n+1),
    Finset.sum_range_succ' (fun k=>((k:ℝ)/((n:ℝ)+1)*a (k-1))*bernstein (n+1) k x) (n+1)]
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_zero,Nat.add_sub_cancel,Nat.zero_sub,sub_self,
    zero_div,zero_mul,add_zero]
  congr 1
  · apply Finset.sum_congr rfl
    intro k _
    ring
  · apply Finset.sum_congr rfl
    intro k _
    ring

theorem shape_grid_mean_range (n : ℕ) (hn : n≠0) (x : I) :
    ∑ k∈Finset.range (n+1),bernstein n k x*((k:ℝ)/n)=(x:ℝ) := by
  rw [Finset.sum_range]
  have he := bernstein_identity hn x
  rw [bernsteinApproximation.apply] at he
  simpa [smul_eq_mul,identity_map,bernstein.z] using he

theorem shape_jensen_lower (n : ℕ) (hn : 0<n) (f : ℝ→ℝ) (hf : ConvexOn ℝ (Icc 0 1) f) (x : I) :
    f x≤shapeApprox n f x := by
  have hp (k : ℕ) (hk : k∈Finset.range (n+1)) : (k:ℝ)/n∈Icc (0:ℝ) 1 :=
    ⟨by positivity,(div_le_one (by exact_mod_cast hn)).mpr (by exact_mod_cast (show k≤n by have he := Finset.mem_range.mp hk; omega))⟩
  have hh := hf.map_sum_le (t:=Finset.range (n+1)) (w:=fun k=>bernstein n k x)
    (p:=fun k=>(k:ℝ)/n) (fun _ _=>bernstein_nonneg) (shape_bernstein_probability n x) hp
  simp only [smul_eq_mul,shape_grid_mean_range n hn.ne' x] at hh
  rw [shapeApprox,shape_poly_eval]
  simpa [shapeData,mul_comm] using hh

theorem shape_elevated_at_zero (n : ℕ) (a : ℕ→ℝ) : shapeElevated n a 0=a 0 := by
  unfold shapeElevated
  norm_num
  have hn : (n:ℝ)+1≠0 := by positivity
  simp [hn]

theorem shape_elevated_at_end (n : ℕ) (a : ℕ→ℝ) : shapeElevated n a (n+1)=a n := by
  unfold shapeElevated
  norm_num
  have hn : (n:ℝ)+1≠0 := by positivity
  simp [hn]

theorem shape_elevated_convex_point (n k : ℕ) (hn : 0<n) (hk : k≤n+1) (f : ℝ→ℝ)
    (hf : ConvexOn ℝ (Icc 0 1) f) :
    shapeData (n+1) f k≤shapeElevated n (shapeData n f) k := by
  rcases eq_or_lt_of_le hk with he|he
  · subst k
    rw [shape_elevated_at_end]
    have hn' : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
    have hs : (n:ℝ)+1≠0 := by positivity
    norm_num [shapeData,hn',hs]
  · by_cases hk0 : k=0
    · subst k
      rw [shape_elevated_at_zero]; simp [shapeData]
    · have hn' : (0:ℝ)<n := by exact_mod_cast hn
      have hs : 0<(n:ℝ)+1 := by positivity
      have hk' : (k:ℝ)≤n := by exact_mod_cast (show k≤n by omega)
      have ha : (k:ℝ)/n∈Icc (0:ℝ) 1 := ⟨by positivity,(div_le_one hn').mpr hk'⟩
      have hb : ((k-1:ℕ):ℝ)/n∈Icc (0:ℝ) 1 :=
        ⟨by positivity,(div_le_one hn').mpr (by exact_mod_cast (show k-1≤n by omega))⟩
      let α : ℝ := ((n:ℝ)+1-k)/((n:ℝ)+1)
      let β : ℝ := (k:ℝ)/((n:ℝ)+1)
      have hα : 0≤α := by unfold α; exact div_nonneg (by linarith) hs.le
      have hβ : 0≤β := by unfold β; positivity
      have hab : α+β=1 := by unfold α β; field_simp; ring
      have hh := hf.2 ha hb hα hβ hab
      have hgrid : α*((k:ℝ)/n)+β*(((k-1:ℕ):ℝ)/n)=(k:ℝ)/((n:ℝ)+1) := by
        unfold α β
        rw [Nat.cast_sub (by omega : 1≤k)]
        push_cast
        field_simp
        ring
      simp only [smul_eq_mul,hgrid] at hh
      simpa [shapeData,shapeElevated,α,β] using hh

theorem shape_elevated_strict_point (n k : ℕ) (hn : 0<n) (hk0 : 0<k) (hk : k<n+1) (f : ℝ→ℝ)
    (hf : StrictConvexOn ℝ (Icc 0 1) f) :
    shapeData (n+1) f k<shapeElevated n (shapeData n f) k := by
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have hs : 0<(n:ℝ)+1 := by positivity
  have hk' : (k:ℝ)≤n := by exact_mod_cast (show k≤n by omega)
  have hk0' : (0:ℝ)<k := by exact_mod_cast hk0
  have ha : (k:ℝ)/n∈Icc (0:ℝ) 1 := ⟨by positivity,(div_le_one hn').mpr hk'⟩
  have hb : ((k-1:ℕ):ℝ)/n∈Icc (0:ℝ) 1 :=
    ⟨by positivity,(div_le_one hn').mpr (by exact_mod_cast (show k-1≤n by omega))⟩
  let α : ℝ := ((n:ℝ)+1-k)/((n:ℝ)+1)
  let β : ℝ := (k:ℝ)/((n:ℝ)+1)
  have hα : 0<α := by unfold α; exact div_pos (by linarith) hs
  have hβ : 0<β := by unfold β; positivity
  have hab : α+β=1 := by unfold α β; field_simp; ring
  have hne : (k:ℝ)/n≠((k-1:ℕ):ℝ)/n := by
    intro h
    have he := (div_left_inj' hn'.ne').mp h
    rw [Nat.cast_sub (by omega : 1≤k),Nat.cast_one] at he
    linarith
  have hh := hf.2 ha hb hne hα hβ hab
  have hgrid : α*((k:ℝ)/n)+β*(((k-1:ℕ):ℝ)/n)=(k:ℝ)/((n:ℝ)+1) := by
    unfold α β
    rw [Nat.cast_sub (by omega : 1≤k)]
    push_cast
    field_simp
    ring
  simp only [smul_eq_mul,hgrid] at hh
  simpa [shapeData,shapeElevated,α,β] using hh

/-- Math Workspace anchor: h-4bb83115ce5c6e70
任意凸 f 在真实闭区间、n≥1，每点 f(x)≤B_{n+1}f(x)≤B_nf(x)；严格凸且 0<x<1 时后一个不等式严格；凹函数方向反转。 -/
theorem shape_convex_decreasing (n : ℕ) (hn : 0<n) (f : ℝ→ℝ) (hf : ConvexOn ℝ (Icc 0 1) f) (x : I) :
    f x≤shapeApprox (n+1) f x ∧ shapeApprox (n+1) f x≤shapeApprox n f x := by
  refine ⟨shape_jensen_lower (n+1) (by omega) f hf x,?_⟩
  unfold shapeApprox
  rw [shape_elevation n (shapeData n f) x,shape_poly_eval,shape_poly_eval]
  apply Finset.sum_le_sum
  intro k hk
  exact mul_le_mul_of_nonneg_right (shape_elevated_convex_point n k hn
    (by have h:=Finset.mem_range.mp hk; omega) f hf) bernstein_nonneg

theorem shape_convex_decreasing_strict (n : ℕ) (hn : 0<n) (f : ℝ→ℝ)
    (hf : StrictConvexOn ℝ (Icc 0 1) f) (x : I) (hx0 : 0<(x:ℝ)) (hx1 : (x:ℝ)<1) :
    shapeApprox (n+1) f x<shapeApprox n f x := by
  unfold shapeApprox
  rw [shape_elevation n (shapeData n f) x,shape_poly_eval,shape_poly_eval]
  apply Finset.sum_lt_sum
  · intro k hk
    exact mul_le_mul_of_nonneg_right (shape_elevated_convex_point n k hn
      (by have h:=Finset.mem_range.mp hk; omega) f hf.convexOn) bernstein_nonneg
  · refine ⟨1,Finset.mem_range.mpr (by omega),?_⟩
    apply mul_lt_mul_of_pos_right (shape_elevated_strict_point n 1 hn (by omega) (by omega) f hf)
    rw [bernstein_apply]
    exact mul_pos (mul_pos (by exact_mod_cast Nat.choose_pos (show 1≤n+1 by omega))
      (pow_pos hx0 _)) (pow_pos (sub_pos.mpr hx1) _)

theorem shape_approx_neg (n : ℕ) (f : ℝ→ℝ) (x : I) : shapeApprox n (-f) x= -shapeApprox n f x := by
  simp only [shapeApprox,shape_poly_eval,shapeData,Pi.neg_apply,neg_mul,Finset.sum_neg_distrib]

theorem shape_concave_increasing (n : ℕ) (hn : 0<n) (f : ℝ→ℝ)
    (hf : ConcaveOn ℝ (Icc 0 1) f) (x : I) :
    shapeApprox n f x≤shapeApprox (n+1) f x ∧ shapeApprox (n+1) f x≤f x := by
  have h := shape_convex_decreasing n hn (-f) hf.neg x
  rw [shape_approx_neg,shape_approx_neg] at h
  exact ⟨by linarith [h.2],by simp at h; linarith [h.1]⟩

def shapeFourData (k : ℕ) : ℝ := if k=0 then 0 else if k=1 then 1 else if k=2 then 3 else 6

theorem shape_four_data_differences :
    shapeDiff 1 shapeFourData 0=1 ∧ shapeDiff 1 shapeFourData 1=2 ∧ shapeDiff 1 shapeFourData 2=3 ∧
    shapeDiff 2 shapeFourData 0=1 ∧ shapeDiff 2 shapeFourData 1=1 := by
  norm_num [shape_diff_one,shape_diff_two,shapeFourData]

theorem shape_four_polynomial (x : ℝ) :
    (shapePoly 3 shapeFourData).eval x=3*x+3*x^2 := by
  simp only [shapePoly,Finset.sum_range_succ]
  norm_num [shapeFourData,bernsteinPolynomial,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_sub,
    Polynomial.eval_natCast,Polynomial.eval_X,Polynomial.eval_one, show Nat.choose 3 1=3 by decide,
    show Nat.choose 3 2=3 by decide]
  ring

theorem shape_four_derivatives (x : ℝ) :
    deriv (fun t=>(shapePoly 3 shapeFourData).eval t) x=3+6*x ∧
    iteratedDeriv 2 (fun t=>(shapePoly 3 shapeFourData).eval t) x=6 := by
  simp_rw [shape_four_polynomial]
  have h1 (t : ℝ) : HasDerivAt (fun s : ℝ=>3*s+3*s^2) (3+6*t) t := by
    convert ((hasDerivAt_id t).const_mul 3).add (((hasDerivAt_id t).pow 2).const_mul 3) using 1
    simp
    ring
  have he : deriv (fun t : ℝ=>3*t+3*t^2)=fun t=>3+6*t := funext (fun t=>(h1 t).deriv)
  rw [he,iteratedDeriv_succ,iteratedDeriv_one,he]
  refine ⟨rfl,?_⟩
  exact (((hasDerivAt_id x).const_mul 6).const_add 3).deriv.trans (by norm_num)

/-- Math Workspace anchor: h-7ec63b496f11afed
三阶读数 0,1,3,6 的实际多项式 3x+3x²、一阶差1,2,3、二阶差1,1；真正导数3+6x与6、整个闭区间严格递增和严格凸。 -/
theorem shape_four_strict_shape :
    StrictMonoOn (fun x : ℝ=>(shapePoly 3 shapeFourData).eval x) (Icc 0 1) ∧
    StrictConvexOn ℝ (Icc 0 1) (fun x : ℝ=>(shapePoly 3 shapeFourData).eval x) := by
  constructor
  · apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (shapePoly 3 shapeFourData).continuous.continuousOn
    intro x hx
    rw [(shape_four_derivatives x).1]
    have h : x∈Icc (0:ℝ) 1 := interior_subset hx
    linarith [h.1]
  · apply strictConvexOn_of_deriv2_pos (convex_Icc _ _) (shapePoly 3 shapeFourData).continuous.continuousOn
    intro x _
    rw [← iteratedDeriv_eq_iterate,(shape_four_derivatives x).2]
    norm_num

theorem shape_raw_variance (n : ℕ) (x : I) :
    ∑ k∈Finset.range (n+1),((k:ℝ)-(n:ℝ)*x)^2*bernstein n k x=(n:ℝ)*x*(1-x) := by
  have h := congrArg (Polynomial.aeval (x:ℝ)) (bernsteinPolynomial.variance ℝ n)
  simp only [map_sum,map_mul,map_pow,map_sub,nsmul_eq_mul,Polynomial.coe_aeval_eq_eval,
    Polynomial.eval_X,Polynomial.eval_natCast,Polynomial.eval_one,bernstein,Polynomial.toContinuousMapOn_apply,
    Polynomial.toContinuousMap_apply] at h ⊢
  convert h using 1
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem shape_raw_deviation (n : ℕ) (x : I) :
    ∑ k∈Finset.range (n+1),|(k:ℝ)-(n:ℝ)*x| *bernstein n k x≤Real.sqrt n/2 := by
  let d (k : ℕ) := |(k:ℝ)-(n:ℝ)*x|
  let p (k : ℕ) := bernstein n k x
  have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul
    (s:=Finset.range (n+1)) (r:=fun k=>d k*p k) (f:=fun k=>d k^2*p k) (g:=p)
    (fun k _=>mul_nonneg (sq_nonneg _) bernstein_nonneg) (fun k _=>bernstein_nonneg)
    (fun k _=>by ring)
  simp only [d,p,sq_abs,shape_raw_variance,shape_bernstein_probability,mul_one] at hcs
  have hquarter : (x:ℝ)*(1-x)≤1/4 := by nlinarith [sq_nonneg ((x:ℝ)-1/2)]
  have hb : (n:ℝ)*x*(1-x)≤(Real.sqrt n/2)^2 := by
    rw [div_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
    nlinarith [mul_le_mul_of_nonneg_left hquarter (Nat.cast_nonneg n : (0:ℝ)≤n)]
  exact le_of_sq_le_sq (hcs.trans hb) (by positivity)

theorem shape_mvt_distance_one (n k : ℕ) (hn : 0<n) (_hk : k+1≤n) (z : ℝ) (x : I)
    (hz : z∈Icc ((k:ℝ)/n) (((k:ℝ)+1)/n)) :
    |z-(x:ℝ)|≤|(k:ℝ)-((n:ℝ)-1)*x|/n+1/n := by
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have he : z-(x:ℝ)=((k:ℝ)-((n:ℝ)-1)*x)/n+(z-(k:ℝ)/n-(x:ℝ)/n) := by field_simp; ring
  rw [he]
  have hg : |z-(k:ℝ)/n-(x:ℝ)/n|≤1/n := by
    apply abs_le.mpr
    have h1 : 0≤(x:ℝ)/n := div_nonneg x.2.1 hn'.le
    have h2 : (x:ℝ)/n≤1/n := div_le_div_of_nonneg_right x.2.2 hn'.le
    have h3 : ((k:ℝ)+1)/n=(k:ℝ)/n+1/n := by ring
    constructor <;> linarith only [hz.1,hz.2,h1,h2,h3] 
  exact (abs_add_le _ _).trans (by rw [abs_div,abs_of_pos hn']; linarith)

/-- Math Workspace anchor: h-e23fd2525461e7c8
任意 n≥1、真实闭区间 C¹ 的 f，若实际单侧端点导数 Lipschitz 常数 L，则逐点/统一误差≤L(√(n−1)/(2n)+1/n)，左端精确 (B_nf)′(0)=n(f(1/n)−f(0))。 -/
theorem shape_derivative_lipschitz (n : ℕ) (hn : 0<n) (f : ℝ→ℝ) (hf : ContDiffOn ℝ 1 f (Icc 0 1))
    (L : ℝ) (hL : 0≤L)
    (hlip : ∀ a b : I,|shapeTarget 1 f hf a-shapeTarget 1 f hf b|≤L*|(a:ℝ)-b|) (x : I) :
    |deriv (shapeApprox n f) (x:ℝ)-shapeTarget 1 f hf x|≤
      L*(Real.sqrt (n-1:ℕ)/(2*(n:ℝ))+1/n) := by
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have hm : ((n-1:ℕ):ℝ)=(n:ℝ)-1 := by rw [Nat.cast_sub (by omega : 1≤n),Nat.cast_one]
  unfold shapeApprox
  rw [← iteratedDeriv_one,shape_analytic_derivative_formula n 1 (by omega),Nat.descFactorial_one,Finset.mul_sum]
  rw [← Finset.mul_sum,← show (∑ k∈Finset.range (n-1+1), shapeTarget 1 f hf x*bernstein (n-1) k x)=shapeTarget 1 f hf x by
    rw [← Finset.mul_sum,shape_bernstein_probability,mul_one]]
  rw [Finset.mul_sum,← Finset.sum_sub_distrib]
  have he : (∑ k∈Finset.range (n-1+1), ((n:ℝ)*(shapeDiff 1 (shapeData n f) k*bernstein (n-1) k x)-
      shapeTarget 1 f hf x*bernstein (n-1) k x))=
    ∑ k∈Finset.range (n-1+1),((n:ℝ)*shapeDiff 1 (shapeData n f) k-shapeTarget 1 f hf x)*bernstein (n-1) k x := by
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [he]
  calc
    _ ≤ ∑ k∈Finset.range (n-1+1),|((n:ℝ)*shapeDiff 1 (shapeData n f) k-shapeTarget 1 f hf x)*bernstein (n-1) k x| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k∈Finset.range (n-1+1),L*(|(k:ℝ)-((n:ℝ)-1)*x|/n+1/n)*bernstein (n-1) k x := by
      apply Finset.sum_le_sum
      intro k hk
      have hk1 : k+1≤n := by have h:=Finset.mem_range.mp hk; omega
      obtain ⟨z,hz,heq⟩ := shape_grid_diff_MVT n 1 k hn hk1 f hf
      have hzI : z∈Icc (0:ℝ) 1 :=
        ⟨(by positivity : (0:ℝ)≤(k:ℝ)/n).trans hz.1,hz.2.trans ((div_le_one hn').mpr (by exact_mod_cast hk1))⟩
      let z' : I := ⟨z,hzI⟩
      rw [abs_mul,abs_of_nonneg bernstein_nonneg]
      apply mul_le_mul_of_nonneg_right _ bernstein_nonneg
      simp only [pow_one] at heq
      rw [heq]
      exact (hlip z' x).trans (mul_le_mul_of_nonneg_left (shape_mvt_distance_one n k hn hk1 z x (by simpa using hz)) hL)
    _ = L*((∑ k∈Finset.range (n-1+1),|(k:ℝ)-((n:ℝ)-1)*x| *bernstein (n-1) k x)/n+1/n) := by
      calc
        _ = ∑ k∈Finset.range (n-1+1), L*((|(k:ℝ)-((n:ℝ)-1)*x| *bernstein (n-1) k x)/n+(1/n)*bernstein (n-1) k x) := by
          apply Finset.sum_congr rfl
          intro k _
          ring
        _ = _ := by rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.sum_div,← Finset.mul_sum,shape_bernstein_probability,mul_one]
    _ ≤ _ := by
      rw [← hm]
      have hd := shape_raw_deviation (n-1) x
      apply mul_le_mul_of_nonneg_left _ hL
      have hd' := div_le_div_of_nonneg_right hd hn'.le
      have heq : (Real.sqrt (n-1:ℕ)/2)/(n:ℝ)=Real.sqrt (n-1:ℕ)/(2*(n:ℝ)) := by ring
      rw [heq] at hd'
      exact add_le_add hd' le_rfl

theorem shape_eval_zero_data (n : ℕ) (a : ℕ→ℝ) : (shapePoly n a).eval 0=a 0 := by
  unfold shapePoly
  simp only [Polynomial.eval_finset_sum,Polynomial.eval_mul,Polynomial.eval_C,bernsteinPolynomial.eval_at_0,mul_ite,mul_one,mul_zero]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro k _ hk; simp [hk]
  · simp

theorem shape_derivative_origin (n : ℕ) (hn : 0<n) (f : ℝ→ℝ) :
    deriv (shapeApprox n f) 0=(n:ℝ)*(f (1/(n:ℝ))-f 0) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [show shapeApprox (m+1) f=(fun x=>(shapePoly (m+1) (shapeData (m+1) f)).eval x) by rfl,
    (shapePoly (m+1) (shapeData (m+1) f)).deriv,shape_poly_derivative,Polynomial.eval_mul,Polynomial.eval_C,
    shape_eval_zero_data]
  simp [shapeData,shapeDelta,Nat.cast_succ]

def shapeHinge (x : ℝ) : ℝ := |x-1/2|

/-- Math Workspace anchor: h-bb021102000c4083
真实折角函数 f(t)=|t−1/2|，B₂ f=B₃ f=1/2−x(1−x)，函数凸但非严格凸。 -/
theorem shape_hinge_equal (x : ℝ) :
    shapeApprox 2 shapeHinge x=1/2-x*(1-x) ∧ shapeApprox 3 shapeHinge x=1/2-x*(1-x) := by
  constructor
  · norm_num [shapeApprox,shapePoly,shapeData,shapeHinge,bernsteinPolynomial,Finset.sum_range_succ,
      Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_pow,Polynomial.eval_sub,
      Polynomial.eval_natCast,Polynomial.eval_X,Polynomial.eval_one,Polynomial.eval_C,
      show Nat.choose 2 1=2 by decide]
    ring
  · norm_num [shapeApprox,shapePoly,shapeData,shapeHinge,bernsteinPolynomial,Finset.sum_range_succ,
      Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_pow,Polynomial.eval_sub,
      Polynomial.eval_natCast,Polynomial.eval_X,Polynomial.eval_one,Polynomial.eval_C,
      show Nat.choose 3 1=3 by decide,show Nat.choose 3 2=3 by decide]
    ring

theorem shape_hinge_convex_not_strict :
    ConvexOn ℝ (Icc 0 1) shapeHinge ∧ ¬ StrictConvexOn ℝ (Icc 0 1) shapeHinge := by
  constructor
  · refine ⟨convex_Icc _ _,?_⟩
    intro x hx y hy a b ha hb hab
    simp only [shapeHinge,smul_eq_mul]
    rw [show a*x+b*y-1/2=a*(x-1/2)+b*(y-1/2) by linarith]
    simpa only [abs_mul,abs_of_nonneg ha,abs_of_nonneg hb] using abs_add_le (a*(x-1/2)) (b*(y-1/2))
  · intro h
    have he := h.2 (show (0:ℝ)∈Icc 0 1 by norm_num) (show (1/2:ℝ)∈Icc 0 1 by norm_num)
      (by norm_num : (0:ℝ)≠1/2) (by norm_num : (0:ℝ)<1/2) (by norm_num : (0:ℝ)<1/2)
      (by norm_num : (1/2:ℝ)+1/2=1)
    norm_num [shapeHinge,smul_eq_mul] at he

def shapeSineProfile (n : ℕ) (x : ℝ) : ℝ := Real.sin (2*Real.pi*n*x)

theorem shape_sine_samples (n : ℕ) (hn : 0<n) (k : ℕ) :
    shapeData n (shapeSineProfile n) k=0 := by
  unfold shapeData shapeSineProfile
  have hnn : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
  rw [show 2*Real.pi*(n:ℝ)*((k:ℝ)/n)=((2*k:ℕ):ℝ)*Real.pi by push_cast; field_simp,
    Real.sin_nat_mul_pi]

/-- Math Workspace anchor: h-f5486fd5e770677d
任意固定 n≥1，连续真实 f=sin(2πnt) 在所有网格处为零，B_n f 恒零但 f 既非不减也非不增；反之同一连续函数所有 n≥1 的 B_n f 不减，f 自身不减。 -/
theorem shape_sine_counterexample (n : ℕ) (hn : 0<n) :
    Continuous (shapeSineProfile n) ∧ (∀ x,shapeApprox n (shapeSineProfile n) x=0) ∧
      ¬ MonotoneOn (shapeSineProfile n) (Icc 0 1) ∧
      ¬ AntitoneOn (shapeSineProfile n) (Icc 0 1) := by
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  let x : ℝ := 1/(4*(n:ℝ))
  let y : ℝ := 3/(4*(n:ℝ))
  have hN1 : (1:ℝ)≤n := by exact_mod_cast hn
  have hx : x∈Icc (0:ℝ) 1 := ⟨by dsimp [x]; positivity,(div_le_one (by positivity)).mpr (by linarith)⟩
  have hy : y∈Icc (0:ℝ) 1 := ⟨by dsimp [y]; positivity,(div_le_one (by positivity)).mpr (by linarith)⟩
  have hxy : x≤y := div_le_div_of_nonneg_right (by norm_num) (by positivity)
  have hX : shapeSineProfile n x=1 := by
    unfold shapeSineProfile x
    rw [show 2*Real.pi*(n:ℝ)*(1/(4*(n:ℝ)))=Real.pi/2 by field_simp; ring,Real.sin_pi_div_two]
  have hY : shapeSineProfile n y= -1 := by
    unfold shapeSineProfile y
    rw [show 2*Real.pi*(n:ℝ)*(3/(4*(n:ℝ)))=2*Real.pi-Real.pi/2 by field_simp; ring,
      Real.sin_two_pi_sub,Real.sin_pi_div_two]
  refine ⟨by unfold shapeSineProfile; fun_prop,?_ ,?_ ,?_⟩
  · intro t
    unfold shapeApprox shapePoly
    simp_rw [shape_sine_samples n hn,C_0,zero_mul,Finset.sum_const_zero,Polynomial.eval_zero]
  · intro h
    have he := h hx hy hxy
    rw [hX,hY] at he
    linarith
  · intro h
    have he := h (show (0:ℝ)∈Icc 0 1 by norm_num) hx hx.1
    rw [hX] at he
    norm_num [shapeSineProfile] at he

theorem shape_monotone_converse (f : ℝ→ℝ) (hf : ContinuousOn f (Icc 0 1))
    (h : ∀ n : ℕ,0<n→MonotoneOn (shapeApprox n f) (Icc 0 1)) :
    MonotoneOn f (Icc 0 1) := by
  let g : C(I,ℝ) := ⟨fun x : I=>f x,hf.restrict⟩
  intro x hx y hy hxy
  let u : I := ⟨x,hx⟩
  let v : I := ⟨y,hy⟩
  have ht (z : I) : Tendsto (fun n=>bernsteinApproximation n g z) atTop (𝓝 (g z)) :=
    (continuous_eval_const z).tendsto _ |>.comp (bernsteinApproximation_uniform g)
  have he : ∀ᶠ n : ℕ in atTop,bernsteinApproximation n g u≤bernsteinApproximation n g v := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [← shape_approx_continuousMap n f hf u,← shape_approx_continuousMap n f hf v]
    exact h n hn hx hy hxy
  exact le_of_tendsto_of_tendsto (ht u) (ht v) he

theorem shape_derivative_noise_difference (n r : ℕ) (hr : r≤n) (a e : ℕ→ℝ) (M : ℝ)
    (hm : ∀ k,|e k|≤M) (x : I) :
    |iteratedDeriv r (fun t : ℝ=>(shapePoly n (a+e)).eval t) x-
      iteratedDeriv r (fun t : ℝ=>(shapePoly n a).eval t) x|≤(n.descFactorial r:ℝ)*2^r*M := by
  have hsub : a+e-a=e := add_sub_cancel_left a e
  have he : shapeDiff r (a+e)-shapeDiff r a=shapeDiff r e := by rw [← shape_diff_sub,hsub]
  rw [shape_analytic_derivative_formula n r hr,shape_analytic_derivative_formula n r hr,← mul_sub,
    ← Finset.sum_sub_distrib]
  simp_rw [← sub_mul,← Pi.sub_apply,he]
  rw [← shape_analytic_derivative_formula n r hr]
  exact shape_derivative_noise n r hr e M hm x

theorem shape_second_noise_exact (n : ℕ) (hn : 2≤n) (a : ℕ→ℝ) (η : ℝ) (hη : 0≤η) :
    (∀ e : ℕ→ℝ,(∀ k, |e k|≤η)→∀ x : I,
      |iteratedDeriv 2 (fun t : ℝ=>(shapePoly n (a+e)).eval t) x-
        iteratedDeriv 2 (fun t : ℝ=>(shapePoly n a).eval t) x|≤4*(n:ℝ)*((n:ℝ)-1)*η) ∧
    ∃ e : ℕ→ℝ,(∀ k,|e k|≤η) ∧
      iteratedDeriv 2 (fun t : ℝ=>(shapePoly n (a+e)).eval t) 0-
        iteratedDeriv 2 (fun t : ℝ=>(shapePoly n a).eval t) 0=4*(n:ℝ)*((n:ℝ)-1)*η := by
  have hd : (n.descFactorial 2:ℝ)*2^2*η=4*(n:ℝ)*((n:ℝ)-1)*η := by
    rw [Nat.descFactorial_succ n 1,Nat.descFactorial_one,Nat.cast_mul,
      Nat.cast_sub (by omega : 1≤n),Nat.cast_one]
    ring
  constructor
  · intro e he x
    rw [← hd]
    exact shape_derivative_noise_difference n 2 hn a e η he x
  · let e : ℕ→ℝ := fun k=>if k=0 then η else if k=1 then -η else if k=2 then η else 0
    have he (k : ℕ) : |e k|≤η := by unfold e; split_ifs <;> simp [abs_of_nonneg hη,hη]
    refine ⟨e,he,?_⟩
    have h (b : ℕ→ℝ) : iteratedDeriv 2 (fun t : ℝ=>(shapePoly n b).eval t) 0=
        (n.descFactorial 2:ℝ)*shapeDiff 2 b 0 := by
      rw [shape_analytic_iterated,shape_poly_iterated n 2 hn]
      dsimp only
      rw [Polynomial.eval_mul,Polynomial.eval_C,shape_eval_zero_data]
    rw [h,h,← mul_sub,shape_diff_two,shape_diff_two]
    simp [e]
    rw [Nat.cast_sub (by omega : 1≤n),Nat.cast_one]
    ring

theorem shape_all_fixed_derivatives (m : ℕ) (f : ℝ→ℝ) (hf : ContDiffOn ℝ (m:ℕ) f (Icc 0 1))
    (r : ℕ) (hr : r≤m) :
    Tendsto (fun n=>shapeDerivMap n r f) atTop (𝓝 (shapeTarget r f (hf.of_le (by exact_mod_cast hr)))) :=
  shape_simultaneous_derivatives r f _

theorem shape_diff_bound_local (r : ℕ) (a : ℕ→ℝ) (M : ℝ) (k : ℕ)
    (h : ∀ j, k≤j→j≤k+r→|a j|≤M) : |shapeDiff r a k|≤2^r*M := by
  induction r generalizing k with
  | zero => simpa [shapeDiff] using h k le_rfl (by omega)
  | succ r ih =>
    simp only [shapeDiff,Function.iterate_succ_apply',shapeDelta] at *
    have h₁ := ih (k+1) (fun j hj hj' =>h j (by omega) (by omega))
    have h₂ := ih k (fun j hj hj'=>h j hj (by omega))
    have he := (abs_sub _ _).trans (add_le_add h₁ h₂)
    rw [pow_succ]
    linarith

theorem shape_derivative_noise_local (n r : ℕ) (hr : r≤n) (a : ℕ→ℝ) (M : ℝ)
    (hm : ∀ k≤n, |a k|≤M) (x : I) :
    |iteratedDeriv r (fun t : ℝ=>(shapePoly n a).eval t) x|≤(n.descFactorial r:ℝ)*2^r*M := by
  rw [shape_analytic_derivative_formula n r hr,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  have h : |∑ k∈Finset.range (n-r+1),shapeDiff r a k*bernstein (n-r) k x|≤2^r*M := by
    calc
      _ ≤ ∑ k∈Finset.range (n-r+1),|shapeDiff r a k*bernstein (n-r) k x| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k∈Finset.range (n-r+1),2^r*M*bernstein (n-r) k x := by
        apply Finset.sum_le_sum
        intro k hk
        rw [abs_mul,abs_of_nonneg bernstein_nonneg]
        have hkr : k+r≤n := by have he:=Finset.mem_range.mp hk; omega
        exact mul_le_mul_of_nonneg_right (shape_diff_bound_local r a M k (fun j _ hj=>hm j (by omega))) bernstein_nonneg
      _ = _ := by rw [← Finset.mul_sum,shape_bernstein_probability,mul_one]
  exact (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)).trans_eq (by ring)

/-- Math Workspace anchor: h-bcdd55cf55781b89
任意 r≤n，若实际有限读数各点误差≤η，前向 r 阶差绝对误差≤2^rη，真实 Bernstein r 阶导数差的统一上界为下降乘积乘2^rη。 -/
theorem shape_derivative_noise_difference_local (n r : ℕ) (hr : r≤n) (a e : ℕ→ℝ) (M : ℝ)
    (hm : ∀ k≤n,|e k|≤M) (x : I) :
    |iteratedDeriv r (fun t : ℝ=>(shapePoly n (a+e)).eval t) x-
      iteratedDeriv r (fun t : ℝ=>(shapePoly n a).eval t) x|≤(n.descFactorial r:ℝ)*2^r*M := by
  have hsub : a+e-a=e := add_sub_cancel_left a e
  have he : shapeDiff r (a+e)-shapeDiff r a=shapeDiff r e := by rw [← shape_diff_sub,hsub]
  rw [shape_analytic_derivative_formula n r hr,shape_analytic_derivative_formula n r hr,← mul_sub,
    ← Finset.sum_sub_distrib]
  simp_rw [← sub_mul,← Pi.sub_apply,he]
  rw [← shape_analytic_derivative_formula n r hr]
  exact shape_derivative_noise_local n r hr e M hm x

/-- Math Workspace anchor: h-4c5b43e8e647efcf
任意 n≥2，对任何原读数与有限 η 有界噪声，最大二阶导数差≤4n(n−1)η；真实误差序列 (η,−η,η,0,…) 在 x=0 精确达到此上界。 -/
theorem shape_second_noise_local_sharp (n : ℕ) (hn : 2≤n) (a : ℕ→ℝ) (η : ℝ) (hη : 0≤η) :
    (∀ e : ℕ→ℝ,(∀ k≤n, |e k|≤η)→∀ x : I,
      |iteratedDeriv 2 (fun t : ℝ=>(shapePoly n (a+e)).eval t) x-
        iteratedDeriv 2 (fun t : ℝ=>(shapePoly n a).eval t) x|≤4*(n:ℝ)*((n:ℝ)-1)*η) ∧
    ∃ e : ℕ→ℝ,(∀ k≤n,|e k|≤η) ∧
      iteratedDeriv 2 (fun t : ℝ=>(shapePoly n (a+e)).eval t) 0-
        iteratedDeriv 2 (fun t : ℝ=>(shapePoly n a).eval t) 0=4*(n:ℝ)*((n:ℝ)-1)*η := by
  constructor
  · intro e he x
    have hh := shape_derivative_noise_difference_local n 2 hn a e η he x
    rw [Nat.descFactorial_succ n 1,Nat.descFactorial_one,Nat.cast_mul,Nat.cast_sub (by omega : 1≤n),Nat.cast_one] at hh
    linarith
  · obtain ⟨e,he,h⟩ := (shape_second_noise_exact n hn a η hη).2
    exact ⟨e,fun k _=>he k,h⟩

end
end MathLibrary.ApproximationTheory
